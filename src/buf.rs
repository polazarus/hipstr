//! The storage operations shared by [`Hip`] (copy-on-write) and [`HipMut`]
//! (uniquely owned, storage cached): each mutating method is written once,
//! as a function generic over [`Buf`], and called by both types' methods.
//!
//! The trait is crate-private: the public methods are inherent, and only
//! crate-private functions name it.

use core::ops::Range;

use crate::enc::Encoding;
use crate::hip::Hip;
use crate::hip_mut::HipMut;
use crate::repr::Repr;

/// Mutable byte storage of an encoded value.
///
/// # Safety
///
/// After [`reserve`](Buf::reserve), the storage is uniquely owned and
/// [`as_mut_ptr`](Buf::as_mut_ptr) points to room for `additional` more bytes
/// after the [`bytes`](Buf::bytes), until the next call that may share or
/// reallocate it.
pub(crate) unsafe trait Buf {
    /// The encoding whose invariant the bytes keep.
    type E: Encoding;

    /// The bytes.
    fn bytes(&self) -> &[u8];

    /// The value, as its slice type.
    #[inline]
    fn inner(&self) -> &<Self::E as Encoding>::Slice {
        // SAFETY: the bytes keep `E`'s invariant
        unsafe { Self::E::from_bytes_unchecked(self.bytes()) }
    }

    /// Makes the storage unique with room for `additional` more bytes.
    fn reserve(&mut self, additional: usize);

    /// The first byte of the storage.
    ///
    /// # Safety
    ///
    /// After `reserve`; writes must keep `E`'s invariant once the length
    /// covers them.
    unsafe fn as_mut_ptr(&mut self) -> *mut u8;

    /// Sets the length.
    ///
    /// # Safety
    ///
    /// After `reserve`, `len` within the room, the bytes initialized and
    /// valid for `E`.
    unsafe fn set_len(&mut self, len: usize);

    /// Shortens to `len` bytes (no effect if longer).
    ///
    /// # Safety
    ///
    /// The kept bytes must be valid for `E`.
    unsafe fn truncate_bytes(&mut self, len: usize);

    /// Appends bytes.
    ///
    /// # Safety
    ///
    /// The result must be valid for `E`.
    unsafe fn push_bytes(&mut self, bytes: &[u8]);

    /// Appends one byte.
    ///
    /// # Safety
    ///
    /// The result must be valid for `E`.
    #[inline]
    unsafe fn push_byte(&mut self, byte: u8) {
        // SAFETY: precondition
        unsafe { self.push_bytes(core::slice::from_ref(&byte)) }
    }

    /// The bytes, mutably (unique storage).
    ///
    /// # Safety
    ///
    /// Writes must keep `E`'s invariant.
    #[inline]
    unsafe fn bytes_mut(&mut self) -> &mut [u8] {
        self.reserve(0);
        let len = self.bytes().len();
        // SAFETY: unique after `reserve`, `len` initialized bytes
        unsafe { core::slice::from_raw_parts_mut(self.as_mut_ptr(), len) }
    }

    /// Resizes to `new_len` bytes, filling with `value`.
    ///
    /// # Safety
    ///
    /// The result must be valid for `E`.
    unsafe fn resize_bytes(&mut self, new_len: usize, value: u8) {
        let len = self.bytes().len();
        if new_len <= len {
            // SAFETY: precondition
            unsafe { self.truncate_bytes(new_len) };
            return;
        }
        self.reserve(new_len - len);
        // SAFETY: room for `new_len` bytes, written before the length covers
        // them
        unsafe {
            self.as_mut_ptr().add(len).write_bytes(value, new_len - len);
            self.set_len(new_len);
        }
    }

    /// Replaces the bytes in `range` by `with`.
    ///
    /// Leaves the value as is (possibly borrowed or shared) when nothing
    /// changes.
    ///
    /// # Safety
    ///
    /// `range` must be in bounds and the result valid for `E`.
    unsafe fn splice_bytes(&mut self, range: Range<usize>, with: &[u8]) {
        let len = self.bytes().len();
        let Range { start, end } = range;
        debug_assert!(start <= end && end <= len);
        if start == end && with.is_empty() {
            return;
        }
        // SAFETY (all blocks): precondition; the bytes in between are only
        // observed once the whole replacement is written
        if end == len {
            unsafe {
                self.truncate_bytes(start);
                self.push_bytes(with);
            }
            return;
        }
        let new_len = len - (end - start) + with.len();
        if new_len > len {
            // fill first, so that every byte up to `new_len` is initialized
            unsafe { self.resize_bytes(new_len, 0) };
        }
        let bytes = unsafe { self.bytes_mut() };
        bytes.copy_within(end..len, start + with.len());
        bytes[start..start + with.len()].copy_from_slice(with);
        unsafe { self.truncate_bytes(new_len) };
    }
}

// SAFETY: `Repr::reserve` makes the value unique with room
unsafe impl<'a, E: Encoding, R: Repr<'a>> Buf for Hip<E, R> {
    type E = E;

    #[inline]
    fn bytes(&self) -> &[u8] {
        self.repr().as_slice()
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        // SAFETY: reserving keeps the bytes
        unsafe { self.repr_mut() }.reserve(additional);
    }

    #[inline]
    unsafe fn as_mut_ptr(&mut self) -> *mut u8 {
        // SAFETY: precondition
        unsafe { self.repr_mut().as_mut_ptr() }
    }

    #[inline]
    unsafe fn set_len(&mut self, len: usize) {
        // SAFETY: precondition
        unsafe { self.repr_mut().set_len(len) }
    }

    #[inline]
    unsafe fn truncate_bytes(&mut self, len: usize) {
        // normalizes: a heap value that fits inline moves inline, borrowed or
        // shared values shrink their view when they can
        // SAFETY: precondition
        unsafe { self.repr_mut() }.truncate(len);
    }

    #[inline]
    unsafe fn push_bytes(&mut self, bytes: &[u8]) {
        // SAFETY: precondition
        unsafe { self.repr_mut() }.extend_from_slice(bytes);
    }

    #[inline]
    unsafe fn push_byte(&mut self, byte: u8) {
        // the representation's fused fast path
        // SAFETY: precondition
        unsafe { self.repr_mut() }.push(byte);
    }

    #[inline]
    unsafe fn bytes_mut(&mut self) -> &mut [u8] {
        // SAFETY: precondition
        unsafe { self.repr_mut() }.to_mut_slice()
    }

    #[inline]
    unsafe fn resize_bytes(&mut self, new_len: usize, value: u8) {
        // SAFETY: precondition
        unsafe { self.repr_mut() }.resize(new_len, value);
    }
}

// SAFETY: the guard's storage is unique and grows on `reserve`
unsafe impl<'a, E: Encoding, R: Repr<'a>> Buf for HipMut<'_, 'a, E, R> {
    type E = E;

    #[inline]
    fn bytes(&self) -> &[u8] {
        self.bytes()
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }

    #[inline]
    unsafe fn as_mut_ptr(&mut self) -> *mut u8 {
        self.raw_ptr()
    }

    #[inline]
    unsafe fn set_len(&mut self, len: usize) {
        // SAFETY: precondition
        unsafe { self.set_len_raw(len) }
    }

    #[inline]
    unsafe fn truncate_bytes(&mut self, len: usize) {
        // SAFETY: precondition
        unsafe { self.truncate_bytes(len) }
    }

    #[inline]
    unsafe fn push_bytes(&mut self, bytes: &[u8]) {
        // SAFETY: precondition
        unsafe { self.push_bytes(bytes) }
    }

    #[inline]
    unsafe fn push_byte(&mut self, byte: u8) {
        // SAFETY: precondition
        unsafe { self.push_byte(byte) }
    }

    #[inline]
    unsafe fn bytes_mut(&mut self) -> &mut [u8] {
        // SAFETY: precondition
        unsafe { self.bytes_mut() }
    }
}
