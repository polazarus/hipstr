//! The storage operations shared by [`Hip`] (copy-on-write) and [`HipMut`]
//! (uniquely owned, storage cached): each mutating method is written once,
//! as a function generic over [`Buf`], and called by both types' methods.
//!
//! The trait is crate-private: the public methods are inherent, and only
//! crate-private functions name it.

#![allow(
    clippy::redundant_pub_crate,
    reason = "crate-internal items are marked `pub(crate)`, not `pub`"
)]
#![cfg_attr(
    not(all(
        any(feature = "bytes", feature = "bstr"),
        any(feature = "str", feature = "path")
    )),
    allow(
        dead_code,
        reason = "the byte and the string families together use every operation"
    )
)]

use core::ops::Range;

use crate::enc::Encoding;
use crate::hip::Hip;
use crate::hip_mut::HipMut;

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
    unsafe fn push_byte(&mut self, byte: u8);

    /// The bytes, mutably (unique storage).
    ///
    /// # Safety
    ///
    /// Writes must keep `E`'s invariant.
    unsafe fn bytes_mut(&mut self) -> &mut [u8];

    /// Resizes to `new_len` bytes, filling with `value`.
    ///
    /// # Safety
    ///
    /// The result must be valid for `E`.
    unsafe fn resize_bytes(&mut self, new_len: usize, value: u8);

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
        if end == len {
            // SAFETY: precondition; the bytes in between are only observed
            // once the whole replacement is written
            unsafe {
                self.truncate_bytes(start);
                self.push_bytes(with);
            }
            return;
        }
        let new_len = len - (end - start) + with.len();
        if new_len > len {
            // fill first, so that every byte up to `new_len` is initialized
            // SAFETY: the zeroes are overwritten before the value is observed
            unsafe { self.resize_bytes(new_len, 0) };
        }
        // SAFETY: precondition: once the tail is moved and the replacement
        // written, the bytes are valid for `E`
        let bytes = unsafe { self.bytes_mut() };
        bytes.copy_within(end..len, start + with.len());
        bytes[start..start + with.len()].copy_from_slice(with);
        // SAFETY: `new_len` is at most the length (grown above if needed),
        // and the first `new_len` bytes are the result
        unsafe { self.truncate_bytes(new_len) };
    }
}

// SAFETY: `Repr::reserve` makes the value unique with room
unsafe impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> Buf for Hip<E, R> {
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
unsafe impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> Buf for HipMut<'_, 'a, E, R> {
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

    unsafe fn resize_bytes(&mut self, new_len: usize, value: u8) {
        let len = self.len();
        if new_len <= len {
            // SAFETY: precondition
            unsafe { self.truncate_bytes(new_len) };
            return;
        }
        self.reserve(new_len - len);
        // SAFETY: room for `new_len` bytes, written before the length covers
        // them
        unsafe {
            self.raw_ptr().add(len).write_bytes(value, new_len - len);
            self.set_len_raw(new_len);
        }
    }
}

/// Compaction state for `retain`/`dedup`/`str::retain`: restores the value if
/// the predicate panics by moving the unprocessed bytes next to the kept
/// prefix. Callers arm it with [`core::mem::DropGuard`].
#[cfg(any(feature = "bytes", feature = "bstr", feature = "str"))]
pub(crate) struct Compact<'g, B: Buf> {
    pub(crate) buf: &'g mut B,
    pub(crate) read: usize,
    pub(crate) write: usize,
    pub(crate) len: usize,
}

#[cfg(any(feature = "bytes", feature = "bstr", feature = "str"))]
impl<B: Buf> Compact<'_, B> {
    /// Finishes compaction: moves the unprocessed bytes next to the kept
    /// prefix and truncates to the kept length.
    pub(crate) fn restore(&mut self) {
        if self.read != self.write {
            // SAFETY: callers preserve `B::E`'s invariant while compacting
            // (`bytes_mut`/`truncate_bytes` contracts).
            unsafe {
                let bytes = self.buf.bytes_mut();
                bytes.copy_within(self.read..self.len, self.write);
                self.buf.truncate_bytes(self.len - (self.read - self.write));
            }
        }
    }
}

/// The draining core, once for [`Hip`] and [`HipMut`]: yields the bytes of
/// `range` and removes them on drop.
#[cfg(any(feature = "bytes", feature = "bstr", feature = "str"))]
pub(crate) struct RawDrain<'g, B: Buf> {
    buf: &'g mut B,
    /// The range removed on drop (emptied once removed).
    range: Range<usize>,
    front: usize,
    back: usize,
}

#[cfg(any(feature = "bytes", feature = "bstr", feature = "str"))]
impl<'g, B: Buf> RawDrain<'g, B> {
    /// # Safety
    ///
    /// `range` must be in bounds and removing it must keep `B::E`'s
    /// invariant.
    #[inline]
    pub(crate) const unsafe fn new(buf: &'g mut B, range: Range<usize>) -> Self {
        Self {
            buf,
            front: range.start,
            back: range.end,
            range,
        }
    }

    /// The bytes not yet yielded.
    #[inline]
    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.buf.bytes()[self.front..self.back]
    }

    /// Skips `n` bytes at the front.
    #[cfg(feature = "str")]
    #[inline]
    pub(crate) const fn advance(&mut self, n: usize) {
        self.front += n;
    }

    /// Skips `n` bytes at the back.
    #[cfg(feature = "str")]
    #[inline]
    pub(crate) const fn advance_back(&mut self, n: usize) {
        self.back -= n;
    }

    #[cfg(any(feature = "bytes", feature = "bstr"))]
    #[inline]
    pub(crate) fn next(&mut self) -> Option<u8> {
        let b = *self.as_slice().first()?;
        self.front += 1;
        Some(b)
    }

    #[cfg(any(feature = "bytes", feature = "bstr"))]
    #[inline]
    pub(crate) fn next_back(&mut self) -> Option<u8> {
        let b = *self.as_slice().last()?;
        self.back -= 1;
        Some(b)
    }

    /// Replaces the range by `with` now.
    pub(crate) fn finish(&mut self, with: &[u8]) {
        let range = core::mem::replace(&mut self.range, 0..0);
        // SAFETY: in bounds and valid to remove (`new`), `with` only for
        // byte strings (callers)
        unsafe { self.buf.splice_bytes(range, with) };
    }
}

#[cfg(any(feature = "bytes", feature = "bstr", feature = "str"))]
impl<B: Buf> Drop for RawDrain<'_, B> {
    fn drop(&mut self) {
        self.finish(&[]);
    }
}
