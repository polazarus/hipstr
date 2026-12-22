//! In-place mutation guard: [`HipMut`].
//!
//! [`mutate`] makes the value uniquely owned once (a borrowed or
//! shared value is copied to a new buffer) and returns a guard that edits it
//! in place, like a `Vec` or a `String`: no copy-on-write check per
//! operation, the start pointer, length and capacity of the storage being
//! cached in the guard. On drop, the guard writes the length back and moves a
//! heap value that fits inline to the inline storage.
//!
//! The point is bulk editing. `Hip`'s own mutating methods copy a borrowed or
//! shared value once and then check the representation and the capacity on
//! every call, and they cannot hand out the raw buffer with its spare
//! capacity. The guard does those checks once; for byte strings it gives the
//! bytes, the spare capacity and the length directly (`as_mut_slice`,
//! `spare_capacity_mut`, `set_len`), while the other families expose their own
//! string/OS-string/path editing API.
//!
//! # Examples
//!
//! ```
//! use hipstr::HipStr;
//!
//! let mut s = HipStr::with_capacity(64);
//! {
//!     let mut m = s.mutate();
//!     for word in ["in", " ", "place"] {
//!         m.push_str(word);
//!     }
//!     assert!(m.capacity() >= 64); // reserved once, no copy per push
//! }
//! assert_eq!(s, "in place");
//! assert!(s.is_inline()); // a heap value that fits inline moves back inline
//! ```
//!
//! # Soundness
//!
//! - The guard holds the only handle, so the value cannot become shared while
//!   it lives. It never gives out `&Hip` (which could be cloned) nor
//!   `&mut Hip` (which could be replaced by a borrowed value).
//! - The value is reached through a raw pointer rather than a `&mut` field:
//!   moving the guard would retag such a field, invalidating `ptr` when it
//!   points into the value's own inline storage. The value is only touched at
//!   sync points (`HipMut::sync`), after which `ptr` and `cap` are read
//!   again.
//! - While the guard lives, the representation's own length is 0: a leaked
//!   guard (`mem::forget`) leaves an empty, valid value, never stale bytes
//!   that could break the encoding's invariant.
//! - A panic inside a `with_hip` closure restores the cached pointer, length
//!   and capacity during unwinding, so a caught panic cannot leave a live
//!   guard with a sentinel length.
//!

#![doc = mutate!()]
#![allow(
    private_bounds,
    reason = "the operations are behind crate-private traits, kept out of the documented API"
)]
#![cfg_attr(
    not(any(feature = "bytes", feature = "bstr")),
    allow(
        dead_code,
        reason = "the byte families use every operation of the guard, the others some"
    )
)]

use core::fmt;
use core::marker::PhantomData;
use core::ops::Deref;
#[cfg(any(feature = "bytes", feature = "str", feature = "bstr"))]
use core::ops::DerefMut;
use core::ptr::NonNull;

use crate::enc::Encoding;
#[cfg(any(feature = "bytes", feature = "bstr"))]
use crate::enc::Unconstrained;
use crate::hip::Hip;
use crate::thin::{TryReserveError, unwrap_or_oom};

/// Length marker: the representation holds the real length (inside a sync).
const SYNCED: usize = usize::MAX;

/// In-place mutation guard returned by `mutate` (see the
/// [module](self) documentation).
///
/// The value is uniquely owned while the guard lives: every operation edits
/// it in place, and `truncate` or `clear` keep the capacity. When the guard
/// is dropped, a heap value that fits inline moves inline.
///
/// # Examples
///
/// ```
/// # use hipstr::HipStr;
/// let mut s = HipStr::borrowed("abc");
/// {
///     let mut m = s.mutate();
///     m.push_str("def");
///     m.push('!');
///     assert_eq!(m.as_str(), "abcdef!");
/// }
/// assert_eq!(s, "abcdef!");
/// ```
pub struct HipMut<'h, 'a, E: Encoding, R: crate::repr::ReprOps<'a>> {
    /// The value, only touched at sync points.
    hip: NonNull<Hip<E, R>>,
    /// First element: in the value's inline storage or in its heap buffer.
    ptr: NonNull<u8>,
    /// The real length (the representation holds 0), or [`SYNCED`].
    len: usize,
    /// Capacity from `ptr`.
    cap: usize,
    marker: PhantomData<(&'h mut Hip<E, R>, &'a ())>,
}

// SAFETY: like `&'h mut Hip<E, R>`
unsafe impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> Send for HipMut<'_, 'a, E, R> where
    Hip<E, R>: Send
{
}
// SAFETY: like `&'h mut Hip<E, R>`
unsafe impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> Sync for HipMut<'_, 'a, E, R> where
    Hip<E, R>: Sync
{
}

/// Takes the storage of a uniquely owned value: its first element, length
/// and capacity, the representation's own length set to 0.
///
/// # Safety
///
/// After a successful `reserve`; the empty value must satisfy the encoding's
/// invariant (true of every guarded encoding).
#[inline]
unsafe fn take<'a, R: crate::repr::ReprOps<'a>>(repr: &mut R) -> (NonNull<u8>, usize, usize) {
    let len = repr.len();
    // SAFETY: precondition. The length is reset *before* the pointer is
    // derived: for an inline value the pointer is into `repr` itself, and
    // any later `&mut repr` (as `set_len` takes) would invalidate it.
    unsafe {
        repr.set_len(0);
        let (ptr, _, capacity) = repr.raw_parts();
        (ptr, len, capacity)
    }
}

/// Grows the storage of a guarded value, out of line: returns the result
/// and the storage again (first element and capacity).
///
/// The guard passes its fields by value rather than itself, so that its
/// address does not escape: the cached fields can stay in registers in the
/// caller's loop (as `Vec` does with `RawVec`).
///
/// # Safety
///
/// `hip` is the value of a live guard, whose real length is `len`.
#[cold]
#[inline(never)]
unsafe fn grow<'a, E: Encoding, R: crate::repr::ReprOps<'a>>(
    hip: NonNull<Hip<E, R>>,
    len: usize,
    additional: usize,
    exact: bool,
) -> (Result<(), TryReserveError>, NonNull<u8>, usize) {
    // SAFETY: valid and exclusively the guard's; unique since its creation,
    // with `len` initialized elements. Reserving keeps the bytes, and leaves
    // the value unique (and unchanged on error).
    unsafe {
        let repr = (*hip.as_ptr()).repr_mut();
        repr.set_len(len);
        let result = repr.try_reserve_with(additional, exact);
        let (ptr, new_len, capacity) = take(repr);
        debug_assert_eq!(new_len, len);
        (result, ptr, capacity)
    }
}

/// Gives the storage back to a guarded value: writes its length back, and
/// moves it inline if it fits.
///
/// # Safety
///
/// `hip` is the value of a guard being dropped, whose real length is `len`
/// (or [`SYNCED`]: already written back).
unsafe fn finish<'a, E: Encoding, R: crate::repr::ReprOps<'a>>(
    hip: NonNull<Hip<E, R>>,
    len: usize,
) {
    // SAFETY: valid and exclusively the guard's; `len` initialized elements
    // valid for `E`
    let repr = unsafe { (*hip.as_ptr()).repr_mut() };
    if len != SYNCED {
        // SAFETY: unique since the guard's creation or its last sync
        unsafe { repr.set_len(len) };
    }
    repr.normalize();
}

impl<'h, 'a, E: Encoding, R: crate::repr::ReprOps<'a>> HipMut<'h, 'a, E, R> {
    /// Makes the value uniquely owned and takes its storage.
    pub(crate) fn new(hip: &'h mut Hip<E, R>) -> Self {
        debug_assert_eq!(E::TERMINATOR, 0, "no guard for terminated encodings");
        // the raw pointer first: everything below derives from it
        let hip = NonNull::from(hip);
        // SAFETY: valid for 'h. Nothing is built before the setup succeeds:
        // a panic in `reserve` leaves no guard to write a length back.
        let (ptr, len, cap) = unsafe {
            let repr = (*hip.as_ptr()).repr_mut();
            repr.reserve(0);
            take(repr)
        };
        Self {
            hip,
            ptr,
            len,
            cap,
            marker: PhantomData,
        }
    }

    /// Reconnects the cached pointer, length and capacity to the value.
    ///
    /// # Safety
    ///
    /// `hip` is the guarded value and its representation holds the real
    /// length.
    #[inline]
    unsafe fn relink(&mut self, hip: &mut Hip<E, R>) {
        // SAFETY: as in `new`
        let (ptr, len, cap) = unsafe {
            let repr = hip.repr_mut();
            repr.reserve(0);
            take(repr)
        };
        self.ptr = ptr;
        self.len = len;
        self.cap = cap;
    }

    /// Runs `f` on the value with its real length, then takes the storage
    /// again (unique again even if `f` shared it).
    ///
    /// If `f` panics, the value stays as `f` left it and the guard's cached
    /// storage is restored during unwinding, so the guard can still be used
    /// or dropped safely.
    ///
    /// # Safety
    ///
    /// `f` must preserve `E`'s invariant.
    unsafe fn sync<T>(&mut self, f: impl FnOnce(&mut Hip<E, R>) -> T) -> T {
        let len = core::mem::replace(&mut self.len, SYNCED);
        let hip_ptr = self.hip.as_ptr();
        // SAFETY: valid and exclusively ours; unique, `len` initialized
        // elements
        unsafe { (*hip_ptr).repr_mut().set_len(len) };
        let mut restore = core::mem::DropGuard::new(self, |guard: &mut Self| {
            // SAFETY: the guarded value is still alive and its representation
            // has the real length (set before `f` ran); restoring it keeps the
            // guard valid on unwinding.
            unsafe {
                let hip = &mut *guard.hip.as_ptr();
                guard.relink(hip);
            }
        });
        // SAFETY: valid and exclusively ours for the duration of `f`; the
        // representation holds its real length and `E`'s invariant holds.
        let hip = unsafe { &mut *hip_ptr };
        let result = f(hip);
        // SAFETY: `hip` still holds the real length and is unique after
        // `relink`; dismiss the guard without running the closure.
        unsafe { restore.relink(hip) };
        let _ = core::mem::DropGuard::dismiss(restore);
        result
    }

    /// Grows the storage (out of line, see [`grow`]).
    #[inline]
    fn grow(&mut self, additional: usize, exact: bool) -> Result<(), TryReserveError> {
        // SAFETY: our value, with our length
        let (result, ptr, cap) = unsafe { grow(self.hip, self.len, additional, exact) };
        self.ptr = ptr;
        self.cap = cap;
        result
    }

    /// Whether `additional` more bytes fit.
    #[inline]
    const fn has_room(&self, additional: usize) -> bool {
        self.cap - self.len >= additional
    }

    /// The bytes.
    #[inline]
    pub(crate) const fn bytes(&self) -> &[u8] {
        // SAFETY: `len` initialized elements at `ptr`, exclusively ours
        unsafe { core::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
    }

    /// The bytes, mutably.
    ///
    /// # Safety
    ///
    /// Writes must preserve `E`'s invariant.
    #[inline]
    pub(crate) const unsafe fn bytes_mut(&mut self) -> &mut [u8] {
        // SAFETY: `len` initialized elements at `ptr`, exclusively ours
        unsafe { core::slice::from_raw_parts_mut(self.ptr.as_ptr(), self.len) }
    }

    /// The first byte of the storage, with room for [`capacity`](Self::capacity)
    /// bytes.
    #[inline]
    pub(crate) const fn raw_ptr(&self) -> *mut u8 {
        self.ptr.as_ptr()
    }

    /// Sets the length.
    ///
    /// # Safety
    ///
    /// `len` at most the capacity, the first `len` bytes initialized and
    /// valid for `E`.
    #[inline]
    pub(crate) const unsafe fn set_len_raw(&mut self, len: usize) {
        debug_assert!(len <= self.cap);
        self.len = len;
    }

    /// Appends bytes.
    ///
    /// # Safety
    ///
    /// The result must satisfy `E`'s invariant.
    #[inline]
    pub(crate) unsafe fn push_bytes(&mut self, bytes: &[u8]) {
        self.reserve(bytes.len());
        // SAFETY: room for `bytes.len()` more; `bytes` cannot alias the
        // storage, exclusively borrowed by `self`
        unsafe {
            self.ptr
                .as_ptr()
                .add(self.len)
                .copy_from_nonoverlapping(bytes.as_ptr(), bytes.len());
        }
        self.len += bytes.len();
    }

    /// Appends one byte.
    ///
    /// # Safety
    ///
    /// The result must satisfy `E`'s invariant.
    #[inline]
    pub(crate) unsafe fn push_byte(&mut self, byte: u8) {
        if self.len == self.cap {
            unwrap_or_oom(self.grow(1, false));
        }
        // SAFETY: room for one more
        unsafe { self.ptr.as_ptr().add(self.len).write(byte) };
        self.len += 1;
    }

    /// Shortens to `len` bytes (no effect if longer), keeping the capacity.
    ///
    /// # Safety
    ///
    /// The result must satisfy `E`'s invariant.
    #[inline]
    pub(crate) const unsafe fn truncate_bytes(&mut self, len: usize) {
        if len < self.len {
            self.len = len;
        }
    }

    /// Runs a method of the value (not ported to the guard yet) with the
    /// real length, then takes the storage again.
    pub(crate) fn with_hip<T>(&mut self, f: impl FnOnce(&mut Hip<E, R>) -> T) -> T {
        // SAFETY: `f` goes through `Hip`'s safe API, which keeps the invariant
        unsafe { self.sync(f) }
    }

    /// The number of bytes.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether there is no byte.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The number of bytes the storage holds without growing.
    #[inline]
    #[must_use]
    pub const fn capacity(&self) -> usize {
        self.cap
    }

    /// Shrinks the capacity as much as possible (see `Vec::shrink_to_fit`);
    /// a value that fits inline moves inline.
    pub fn shrink_to_fit(&mut self) {
        self.with_hip(Hip::shrink_to_fit);
    }

    /// Shrinks the capacity to at least `min_capacity` and the length (see
    /// `Vec::shrink_to`).
    pub fn shrink_to(&mut self, min_capacity: usize) {
        self.with_hip(|hip| hip.shrink_to(min_capacity));
    }

    /// Removes every byte, keeping the capacity.
    #[inline]
    pub const fn clear(&mut self) {
        self.len = 0;
    }

    /// Reserves room for at least `additional` more bytes, growing
    /// geometrically.
    ///
    /// # Panics
    ///
    /// On capacity overflow.
    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        if !self.has_room(additional) {
            unwrap_or_oom(self.grow(additional, false));
        }
    }

    /// Reserves room for at least `additional` more bytes, without
    /// deliberate over-allocation.
    ///
    /// # Panics
    ///
    /// On capacity overflow.
    #[inline]
    pub fn reserve_exact(&mut self, additional: usize) {
        if !self.has_room(additional) {
            unwrap_or_oom(self.grow(additional, true));
        }
    }

    /// Tries to reserve room for at least `additional` more bytes.
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure; the value is unchanged.
    #[inline]
    pub fn try_reserve(
        &mut self,
        additional: usize,
    ) -> Result<(), alloc::collections::TryReserveError> {
        if self.has_room(additional) {
            return Ok(());
        }
        self.grow(additional, false)
            .map_err(TryReserveError::into_std)
    }

    /// Tries to reserve room for at least `additional` more bytes, without
    /// deliberate over-allocation.
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure; the value is unchanged.
    #[inline]
    pub fn try_reserve_exact(
        &mut self,
        additional: usize,
    ) -> Result<(), alloc::collections::TryReserveError> {
        if self.has_room(additional) {
            return Ok(());
        }
        self.grow(additional, true)
            .map_err(TryReserveError::into_std)
    }
}

impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> Drop for HipMut<'_, 'a, E, R> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: our value, with our length; not used afterwards
        unsafe { finish(self.hip, self.len) };
    }
}

impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> Deref for HipMut<'_, 'a, E, R> {
    type Target = E::Slice;

    #[inline]
    fn deref(&self) -> &E::Slice {
        // SAFETY: the bytes keep `E`'s invariant
        unsafe { E::from_bytes_unchecked(self.bytes()) }
    }
}

impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> AsRef<E::Slice> for HipMut<'_, 'a, E, R> {
    #[inline]
    fn as_ref(&self) -> &E::Slice {
        self
    }
}

impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> fmt::Debug for HipMut<'_, 'a, E, R>
where
    E::Slice: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

/// Declares `mutate` for the encodings that have a guard (not C strings:
/// nothing to mutate there).
macro_rules! impl_mutate {
    ($($(#[$cfg:meta])* $enc:ty;)*) => {$(
        $(#[$cfg])*
        impl<'a, R: crate::repr::ReprOps<'a>> Hip<$enc, R> {
            /// Returns a guard that edits the value in place, like a
            /// `String` or `Vec` would (see [`HipMut`]).
            ///
            /// A borrowed or shared value is copied first; an inline or
            /// uniquely owned one is used as is. When the guard is dropped,
            /// a heap value that fits inline moves inline.
            ///
            /// # Examples
            ///
            /// ```
            /// # use hipstr::HipStr;
            /// let mut a = HipStr::from("a string long enough to live on the heap");
            /// let b = a.clone(); // shares the buffer, no copy
            /// let shared = a.as_ptr();
            ///
            /// a.mutate().push_str("!"); // copies once, then edits in place
            ///
            /// assert_eq!(b, "a string long enough to live on the heap");
            /// assert_eq!(a, "a string long enough to live on the heap!");
            /// assert_ne!(a.as_ptr(), shared);
            /// ```
            #[inline]
            pub fn mutate(&mut self) -> HipMut<'_, 'a, $enc, R> {
                HipMut::new(self)
            }
        }
    )*};
}

impl_mutate! {
    #[cfg(feature = "bytes")] crate::enc::Bytes;
    #[cfg(feature = "str")] crate::enc::Str;
    #[cfg(feature = "bstr")] crate::enc::BStr;
    #[cfg(feature = "osstr")] crate::enc::OsStr;
    #[cfg(feature = "path")] crate::enc::Path;
}

// ----- byte strings -----

#[cfg(any(feature = "bytes", feature = "bstr"))]
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, E, R> {
    /// The bytes.
    #[inline]
    #[must_use]
    pub const fn as_slice(&self) -> &[u8] {
        self.bytes()
    }

    /// The bytes, mutably.
    #[inline]
    #[must_use]
    pub const fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: no invariant
        unsafe { self.bytes_mut() }
    }

    /// A raw pointer to the first byte, valid for [`capacity`](Self::capacity)
    /// bytes, until the next operation on the guard or its drop.
    #[inline]
    #[must_use]
    pub const fn as_mut_ptr(&mut self) -> *mut u8 {
        self.ptr.as_ptr()
    }

    /// The spare capacity, as uninitialized bytes (see
    /// `Vec::spare_capacity_mut`).
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::with_capacity(4);
    /// {
    ///     let mut m = b.mutate();
    ///     let spare = m.spare_capacity_mut();
    ///     spare[0].write(b'a');
    ///     spare[1].write(b'b');
    ///     // SAFETY: the two bytes above were just initialized
    ///     unsafe { m.set_len(2) };
    ///     assert_eq!(m.as_slice(), b"ab");
    /// }
    /// assert_eq!(b, b"ab");
    /// ```
    #[inline]
    #[must_use]
    pub const fn spare_capacity_mut(&mut self) -> &mut [core::mem::MaybeUninit<u8>] {
        // SAFETY: `cap - len` slots past the elements, exclusively ours
        unsafe {
            core::slice::from_raw_parts_mut(
                self.ptr.as_ptr().add(self.len).cast(),
                self.cap - self.len,
            )
        }
    }

    /// Sets the length (see `Vec::set_len`).
    ///
    /// # Safety
    ///
    /// `new_len` must be at most the capacity, the first `new_len` bytes
    /// initialized.
    #[inline]
    pub const unsafe fn set_len(&mut self, new_len: usize) {
        debug_assert!(new_len <= self.cap);
        self.len = new_len;
    }

    /// Appends a byte.
    #[inline]
    pub fn push(&mut self, byte: u8) {
        // SAFETY: no invariant
        unsafe { self.push_byte(byte) }
    }

    /// Appends bytes.
    #[inline]
    pub fn extend_from_slice(&mut self, bytes: &[u8]) {
        // SAFETY: no invariant
        unsafe { self.push_bytes(bytes) }
    }

    /// Removes and returns the last byte, if any.
    #[inline]
    pub const fn pop(&mut self) -> Option<u8> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        // SAFETY: initialized byte, just dropped from the length
        Some(unsafe { self.ptr.as_ptr().add(self.len).read() })
    }

    /// Shortens to `len` bytes (no effect if longer), keeping the capacity.
    #[inline]
    pub const fn truncate(&mut self, len: usize) {
        // SAFETY: no invariant
        unsafe { self.truncate_bytes(len) }
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> DerefMut for HipMut<'_, 'a, crate::enc::Bytes, R> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [u8] {
        self.as_mut_slice()
    }
}

#[cfg(feature = "bstr")]
impl<'a, R: crate::repr::ReprOps<'a>> DerefMut for HipMut<'_, 'a, crate::enc::BStr, R> {
    #[inline]
    fn deref_mut(&mut self) -> &mut ::bstr::BStr {
        ::bstr::ByteSlice::as_bstr_mut(self.as_mut_slice())
    }
}

#[cfg(any(feature = "bytes", feature = "bstr"))]
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> AsMut<[u8]> for HipMut<'_, 'a, E, R> {
    #[inline]
    fn as_mut(&mut self) -> &mut [u8] {
        self.as_mut_slice()
    }
}

#[cfg(any(feature = "bytes", feature = "bstr"))]
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> Extend<u8> for HipMut<'_, 'a, E, R> {
    fn extend<I: IntoIterator<Item = u8>>(&mut self, iter: I) {
        let iter = iter.into_iter();
        self.reserve(iter.size_hint().0);
        iter.for_each(|byte| self.push(byte));
    }
}

#[cfg(any(feature = "bytes", feature = "bstr"))]
impl<'b, 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> Extend<&'b u8>
    for HipMut<'_, 'a, E, R>
{
    fn extend<I: IntoIterator<Item = &'b u8>>(&mut self, iter: I) {
        self.extend(iter.into_iter().copied());
    }
}

// ----- UTF-8 strings -----

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, crate::enc::Str, R> {
    /// The string.
    #[inline]
    #[must_use]
    pub const fn as_str(&self) -> &str {
        // SAFETY: valid UTF-8 (type invariant)
        unsafe { core::str::from_utf8_unchecked(self.bytes()) }
    }

    /// The string, mutably.
    #[inline]
    #[must_use]
    pub const fn as_mut_str(&mut self) -> &mut str {
        // SAFETY: valid UTF-8, and `&mut str` keeps it so
        unsafe { core::str::from_utf8_unchecked_mut(self.bytes_mut()) }
    }

    /// Appends a character.
    #[inline]
    pub fn push(&mut self, ch: char) {
        if ch.is_ascii() {
            // SAFETY: an ASCII byte is a whole character
            unsafe { self.push_byte(ch as u8) };
        } else {
            self.push_str(ch.encode_utf8(&mut [0; 4]));
        }
    }

    /// Appends a string slice.
    #[inline]
    pub fn push_str(&mut self, s: &str) {
        // SAFETY: valid UTF-8 appended to valid UTF-8
        unsafe { self.push_bytes(s.as_bytes()) }
    }

    /// Removes and returns the last character, if any.
    #[inline]
    pub fn pop(&mut self) -> Option<char> {
        let ch = self.as_str().chars().next_back()?;
        // SAFETY: drops a whole character
        unsafe { self.truncate_bytes(self.len - ch.len_utf8()) };
        Some(ch)
    }

    /// Shortens to `new_len` bytes (no effect if longer), keeping the
    /// capacity.
    ///
    /// # Panics
    ///
    /// If `new_len` is not on a character boundary.
    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        if new_len < self.len {
            assert!(
                self.as_str().is_char_boundary(new_len),
                "new length is not on a char boundary"
            );
            // SAFETY: on a character boundary
            unsafe { self.truncate_bytes(new_len) };
        }
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> DerefMut for HipMut<'_, 'a, crate::enc::Str, R> {
    #[inline]
    fn deref_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> AsMut<str> for HipMut<'_, 'a, crate::enc::Str, R> {
    #[inline]
    fn as_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Display for HipMut<'_, 'a, crate::enc::Str, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Write for HipMut<'_, 'a, crate::enc::Str, R> {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
        Ok(())
    }

    #[inline]
    fn write_char(&mut self, c: char) -> fmt::Result {
        self.push(c);
        Ok(())
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> Extend<char> for HipMut<'_, 'a, crate::enc::Str, R> {
    fn extend<I: IntoIterator<Item = char>>(&mut self, iter: I) {
        let iter = iter.into_iter();
        self.reserve(iter.size_hint().0);
        iter.for_each(|ch| self.push(ch));
    }
}

#[cfg(feature = "str")]
impl<'b, 'a, R: crate::repr::ReprOps<'a>> Extend<&'b str> for HipMut<'_, 'a, crate::enc::Str, R> {
    fn extend<I: IntoIterator<Item = &'b str>>(&mut self, iter: I) {
        iter.into_iter().for_each(|s| self.push_str(s));
    }
}

#[cfg(feature = "str")]
macro_rules! str_extend {
    ($([$($l:lifetime)?] $t:ty => |$m:ident, $v:ident| $e:expr;)*) => {$(
        impl<'a, $($l,)? R: crate::repr::ReprOps<'a>> Extend<$t> for HipMut<'_, 'a, crate::enc::Str, R> {
            fn extend<I: IntoIterator<Item = $t>>(&mut self, iter: I) {
                iter.into_iter().for_each(|$v| {
                    let $m = &mut *self;
                    $e;
                });
            }
        }
    )*};
}

#[cfg(feature = "str")]
str_extend! {
    ['c] &'c char => |m, c| m.push(*c);
    [] alloc::string::String => |m, s| m.push_str(&s);
    [] alloc::boxed::Box<str> => |m, s| m.push_str(&s);
    ['c] alloc::borrow::Cow<'c, str> => |m, s| m.push_str(&s);
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> core::ops::AddAssign<&str>
    for HipMut<'_, 'a, crate::enc::Str, R>
{
    #[inline]
    fn add_assign(&mut self, rhs: &str) {
        self.push_str(rhs);
    }
}

#[cfg(feature = "bstr")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Write for HipMut<'_, 'a, crate::enc::BStr, R> {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.extend_from_slice(s.as_bytes());
        Ok(())
    }
}

// ----- OS strings and paths -----

#[cfg(feature = "osstr")]
macro_rules! os_extend {
    ($([$($l:lifetime)?] $t:ty;)*) => {$(
        impl<'a, $($l,)? R: crate::repr::ReprOps<'a>> Extend<$t> for HipMut<'_, 'a, crate::enc::OsStr, R> {
            fn extend<I: IntoIterator<Item = $t>>(&mut self, iter: I) {
                iter.into_iter().for_each(|s| self.push(s));
            }
        }
    )*};
}

#[cfg(feature = "osstr")]
os_extend! {
    ['c] &'c std::ffi::OsStr;
    [] std::ffi::OsString;
    ['c] alloc::borrow::Cow<'c, std::ffi::OsStr>;
}

#[cfg(feature = "osstr")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Write for HipMut<'_, 'a, crate::enc::OsStr, R> {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push(s);
        Ok(())
    }
}

#[cfg(feature = "path")]
impl<'a, R: crate::repr::ReprOps<'a>, P: AsRef<std::path::Path>> Extend<P>
    for HipMut<'_, 'a, crate::enc::Path, R>
{
    /// Pushes each path (see `PathBuf::push`).
    fn extend<I: IntoIterator<Item = P>>(&mut self, iter: I) {
        iter.into_iter().for_each(|p| self.push(p));
    }
}

#[cfg(feature = "osstr")]
impl<'a, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, crate::enc::OsStr, R> {
    /// The OS string.
    #[inline]
    #[must_use]
    pub fn as_os_str(&self) -> &std::ffi::OsStr {
        self
    }
}

#[cfg(feature = "path")]
impl<'a, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, crate::enc::Path, R> {
    /// The path.
    #[inline]
    #[must_use]
    pub fn as_path(&self) -> &std::path::Path {
        self
    }
}

#[cfg(test)]
mod tests;
