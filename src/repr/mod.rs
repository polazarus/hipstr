//! The three representations, behind the crate-internal [`Repr`] trait.
//!
//! | Repr      | Size    | Inline (`u8`, 64-bit) | Borrowed | Heap       | Slicing |
//! |-----------|---------|-----------------------|----------|------------|---------|
//! | [`Wide`]  | 3 words | 23                    | yes      | thin + vec | yes     |
//! | [`Small`] | 2 words | 15                    | yes      | thin + vec | no      |
//! | [`Tiny`]  | 1 word  | 7                     | no       | thin + vec | no      |
//!
//! All three share the heap handle [`Owner`](owner::Owner) and the inline
//! vector machinery; they only differ by how they pack the cases into words.
//!
//! Conventions shared by every representation:
//!
//! - empty non-borrowed values are inline (no allocation; a 3-word value
//!   borrowed from an empty slice stays borrowed);
//! - `ReprOps::from_slice` and `ReprOps::from_vec` go inline when the elements
//!   fit, otherwise a thin heap (slice) or an adopted vector (without copying);
//! - mutation goes through [`ReprOps::try_reserve`], which makes the value
//!   uniquely owned (copy-on-write) before handing out raw access.

#![allow(
    clippy::redundant_pub_crate,
    private_bounds,
    reason = "crate-internal items are `pub(crate)`; the operations are behind crate-private traits"
)]

use alloc::vec::Vec;

use crate::thin::TryReserveError;

#[cfg(feature = "hip")]
pub(crate) mod owner;
#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
pub(crate) mod parts;
#[cfg(feature = "small")]
pub(crate) mod small;
#[cfg(any(feature = "small", feature = "tiny"))]
pub(crate) mod thin_owner;
#[cfg(feature = "tiny")]
pub(crate) mod tiny;
#[cfg(feature = "hip")]
pub(crate) mod wide;

#[cfg(test)]
mod tests;

#[cfg(feature = "small")]
pub use small::Small;
#[cfg(feature = "tiny")]
pub use tiny::Tiny;
#[cfg(feature = "hip")]
pub use wide::Wide;

/// Invokes `$m!` with every enabled representation, each as
/// `#[cfg(..)] [lifetime] type` (the lifetime parameter, if any, and the type
/// generic over a backend `B`).
macro_rules! for_each_repr {
    ($m:ident) => {
        $m! {
            #[cfg(feature = "hip")] ['a] $crate::Wide<'a, B>,
            #[cfg(feature = "small")] ['a] $crate::Small<'a, B>,
            #[cfg(feature = "tiny")] [] $crate::Tiny<B>,
        }
    };
}
pub(crate) use for_each_repr;

/// Heap kind of a value: a thin buffer (header and bytes in one allocation)
/// or an adopted vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapKind {
    Thin,
    #[cfg_attr(
        not(feature = "hip"),
        allow(dead_code, reason = "only the 3-word representation adopts vectors")
    )]
    Vec,
}

/// Current case of a representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Inline,
    #[cfg_attr(
        not(any(feature = "hip", feature = "small")),
        allow(dead_code, reason = "the 1-word representation never borrows")
    )]
    Borrowed,
    Heap(HeapKind),
}

mod sealed {
    /// Only the crate's representations implement [`Repr`](super::Repr).
    pub trait Sealed {}

    #[cfg(feature = "hip")]
    impl<B: crate::backend::Backend> Sealed for super::Wide<'_, B> {}
    #[cfg(feature = "small")]
    impl<B: crate::backend::Backend> Sealed for super::Small<'_, B> {}
    #[cfg(feature = "tiny")]
    impl<B: crate::backend::Backend> Sealed for super::Tiny<B> {}
}

/// Compile-time checks of the `ReprOps::Owned` contract (see the safety
/// section of [`Repr`]): each `Owned` is the representation at `'static`,
/// and each representation is covariant in its lifetime. A wrong `Owned` or
/// an invariant field fails to type-check here.
#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
#[expect(dead_code, reason = "type-checked, never called")]
mod owned_contract {
    use super::Repr;
    use crate::backend::Backend;

    #[cfg(feature = "hip")]
    #[cfg_attr(coverage_nightly, coverage(off))]
    const fn wide<'a, B: Backend>(
        owned: <super::Wide<'a, B> as Repr<'a>>::Owned,
    ) -> super::Wide<'a, B> {
        let same: super::Wide<'static, B> = owned;
        same // covariance: `'static` shortens to `'a`
    }

    #[cfg(feature = "small")]
    #[cfg_attr(coverage_nightly, coverage(off))]
    const fn small<'a, B: Backend>(
        owned: <super::Small<'a, B> as Repr<'a>>::Owned,
    ) -> super::Small<'a, B> {
        let same: super::Small<'static, B> = owned;
        same
    }

    #[cfg(feature = "tiny")]
    #[cfg_attr(coverage_nightly, coverage(off))]
    const fn tiny<B: Backend>(owned: <super::Tiny<B> as Repr<'static>>::Owned) -> super::Tiny<B> {
        owned
    }
}

/// A representation of a copy-on-write sequence of `u8`.
///
/// # Safety
///
/// Implementors guarantee that, after a successful `try_reserve`, the value
/// is uniquely owned, `as_mut_ptr` points to `capacity` slots of which the
/// first `len` are initialized, and `set_len` updates the length seen by
/// `as_slice`. Those guarantees hold until the next call to a method taking
/// `&self` that may share the value (namely [`Clone::clone`]).
///
/// Implementors also guarantee that [`Owned`](Repr::Owned) is the same type
/// with `'a` replaced by `'static` (same layout and invariants), and that
/// the type is covariant in `'a`. The crate moves values across lifetimes
/// by reinterpreting them, which relies on both:
///
/// - from `'a` to `'static`, when the value is not borrowed (nothing in it
///   depends on `'a`): `into_owned`, and the conversions between
///   representations (`parts::convert`);
/// - from `'static` back to any `'a` (`parts::from_owned`), sound by
///   covariance.
///
/// Both are checked at compile time for the crate's representations.
///
/// The representation operations are crate-internal: public code names
/// representations and uses them through [`Hip`](crate::Hip), not through
/// these methods. Write generic code over the family encoding (and backend)
/// with a concrete representation such as `Wide<'a, B>`, `Small<'a, B>` or
/// `Tiny<B>`. The trait itself is crate-internal too (not re-exported at the
/// crate root).
///
/// ```compile_fail,E0599
/// use hipstr::{Arc, Wide};
/// let mut w: Wide<'static, Arc> = Default::default();
/// w.push(1);
/// ```
pub unsafe trait Repr<'a>: Clone + Sized + sealed::Sealed {
    /// Size in words.
    const WORDS: usize;

    /// The same representation with the lifetime `'static`: the same type
    /// with `'a` replaced (see the trait's safety section).
    type Owned: Repr<'static, Owned = Self::Owned> + ReprOps<'static> + 'static;

    /// The backend of the heap buffers.
    type Backend: crate::backend::Backend;

    /// Maximal number of elements stored inline.
    const INLINE_CAPACITY: usize;

    /// Maximal number of elements.
    const MAX_LEN: usize;

    /// Whether borrowed slices are kept as is (otherwise they are copied).
    const BORROWS: bool;

    /// Whether vectors are adopted without copying (`from_vec`, and
    /// `into_vec` of a unique adopted vector); otherwise they are copied
    /// into a thin buffer.
    const ADOPTS_VEC: bool;
}

/// The operations of [`Repr`] (crate-internal: `Repr` names the
/// representation, the methods live here so they stay out of the public API,
/// as with `Counter`/`CounterOps`).
///
/// # Safety
///
/// Implementors must uphold the operating invariants documented on [`Repr`]:
/// maintaining valid storage after each operation, updating the length seen
/// by `as_slice`, and only handing out raw access when uniquely owned.
#[allow(
    dead_code,
    reason = "operations mirror the Repr tests and internal API even where a feature set does not call them"
)]
pub(crate) unsafe trait ReprOps<'a>: sealed::Sealed + Repr<'a> {
    /// The empty value (inline).
    fn new() -> Self;

    /// A copy of `slice`: inline when it fits, otherwise a new heap buffer.
    fn from_slice(slice: &[u8]) -> Self;

    /// Borrows `slice` if the representation supports it, copies it otherwise.
    fn from_borrowed(slice: &'a [u8]) -> Self;

    /// Adopts the vector's buffer if it does not fit inline.
    fn from_vec(vec: Vec<u8>) -> Self;

    /// The current case: inline, borrowed or heap.
    fn kind(&self) -> Kind;

    /// Takes the value apart, without copying a heap buffer (see
    /// [`parts`]).
    #[doc(hidden)]
    #[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
    fn into_parts(self) -> parts::Parts<'a, <Self as Repr<'a>>::Backend>;

    /// Rebuilds a value from parts it can hold as they are (see
    /// [`parts`]).
    ///
    /// # Errors
    ///
    /// Gives the parts back if they need a copy.
    #[doc(hidden)]
    #[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
    fn try_from_parts(
        parts: parts::Parts<'a, <Self as Repr<'a>>::Backend>,
    ) -> Result<Self, parts::Parts<'a, <Self as Repr<'a>>::Backend>>;

    /// The elements.
    fn as_slice(&self) -> &[u8];

    /// The number of elements.
    fn len(&self) -> usize;

    /// Whether there is no element.
    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Makes the value independent of the borrow, copying borrowed data.
    fn into_owned(self) -> <Self as Repr<'a>>::Owned;

    /// The borrowed slice, with its full lifetime, if the value is borrowed.
    fn as_borrowed(&self) -> Option<&'a [u8]>;

    /// Converts into a vector, in O(1) for a unique adopted vector.
    fn into_vec(self) -> Vec<u8>;

    /// Whether the value can be mutated in place (inline or unique heap).
    fn is_unique(&self) -> bool;

    /// Makes the value uniquely owned with room for `additional` more
    /// elements; when growing, `exact` asks for no more than needed
    /// (otherwise the capacity may grow geometrically).
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure; the value is unchanged.
    fn try_reserve_with(&mut self, additional: usize, exact: bool) -> Result<(), TryReserveError>;

    /// Makes the value uniquely owned with room for `additional` more
    /// elements, growing geometrically.
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure; the value is unchanged.
    #[inline]
    fn try_reserve(&mut self, additional: usize) -> Result<(), TryReserveError> {
        if self.has_room(additional) {
            return Ok(());
        }
        self.try_reserve_slow(additional, false)
    }

    /// Whether `additional` more elements fit in uniquely owned storage, which
    /// is what the inlined fast path of `push` and of the
    /// `reserve` methods needs.
    ///
    /// `capacity()` alone is not enough: it is the *owner's* capacity, shared
    /// or not, hence `is_unique`.
    #[inline]
    fn has_room(&self, additional: usize) -> bool {
        self.len()
            .checked_add(additional)
            .is_some_and(|required| required <= self.capacity() && self.is_unique())
    }

    /// The out-of-line half of the `reserve` methods: unsharing, growing, or
    /// leaving the inline representation.
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure; the value is unchanged.
    #[cold]
    #[inline(never)]
    fn try_reserve_slow(&mut self, additional: usize, exact: bool) -> Result<(), TryReserveError> {
        self.try_reserve_with(additional, exact)
    }

    /// Makes the value uniquely owned with room for `additional` more
    /// elements, without deliberate over-allocation.
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure; the value is unchanged.
    #[inline]
    fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError> {
        if self.has_room(additional) {
            return Ok(());
        }
        self.try_reserve_slow(additional, true)
    }

    /// Capacity of the owned storage.
    ///
    /// Only meaningful after a successful `try_reserve`.
    fn capacity(&self) -> usize;

    /// Shrinks the visible length to `len` (`0 < len < self.len()`) in O(1)
    /// without copying or touching shared storage, if the representation
    /// can (borrowed or heap views). Returns `false` otherwise.
    fn shrink_view(&mut self, len: usize) -> bool;

    /// Shrinks the storage of a uniquely owned heap value to about `target`
    /// elements (`len <= target`), in place (`realloc`). Returns `Ok(false)`,
    /// doing nothing, if the value is not a unique heap value.
    ///
    /// # Errors
    ///
    /// If the allocator fails; the value is then unchanged.
    fn try_shrink_in_place(&mut self, target: usize) -> Result<bool, TryReserveError>;

    /// Whether a heap value shows only part of its buffer (so that a copy
    /// could let the rest be freed).
    fn is_partial_view(&self) -> bool;

    /// The elements from `at` on (`at <= len`), as a new value: a copy by
    /// default, an O(1) shared slice for representations that can.
    #[inline]
    #[must_use]
    fn split_tail(&self, at: usize) -> Self {
        Self::from_slice(&self.as_slice()[at..])
    }

    /// Raw pointer to the owned storage.
    ///
    /// # Safety
    ///
    /// Must follow a successful `try_reserve`.
    unsafe fn as_mut_ptr(&mut self) -> *mut u8;

    /// Sets the length.
    ///
    /// # Safety
    ///
    /// Must follow a successful `try_reserve`, with
    /// `len <= capacity` and the first `len` elements initialized.
    unsafe fn set_len(&mut self, len: usize);

    /// The owned storage as `(elements, len, capacity)`, the capacity
    /// counted from the first element: what a mutation guard caches.
    ///
    /// # Safety
    ///
    /// Must follow a successful `try_reserve`.
    #[doc(hidden)]
    #[inline]
    unsafe fn raw_parts(&mut self) -> (core::ptr::NonNull<u8>, usize, usize) {
        let len = self.len();
        let capacity = self.capacity();
        debug_assert!(len <= capacity);
        // SAFETY: unique storage (precondition), inline or heap: never null
        let ptr = unsafe { core::ptr::NonNull::new_unchecked(self.as_mut_ptr()) };
        (ptr, len, capacity)
    }

    /// Moves a heap value that fits inline to the inline storage (the
    /// normalization a mutation guard defers to its drop).
    #[doc(hidden)]
    #[inline]
    fn normalize(&mut self) {
        if matches!(self.kind(), Kind::Heap(_)) && self.len() <= <Self as Repr<'a>>::INLINE_CAPACITY
        {
            *self = Self::from_slice(self.as_slice());
        }
    }

    // ----- provided methods, written once for every representation -----

    /// Like `try_reserve`, aborting on allocation
    /// failure (panicking on capacity overflow).
    #[inline]
    fn reserve(&mut self, additional: usize) {
        crate::thin::unwrap_or_oom(self.try_reserve(additional));
    }

    /// Mutable access, copying first if shared or borrowed.
    #[inline]
    fn to_mut_slice(&mut self) -> &mut [u8] {
        self.reserve(0);
        let len = self.len();
        // SAFETY: unique after `reserve`, `len` initialized elements
        unsafe { core::slice::from_raw_parts_mut(self.as_mut_ptr(), len) }
    }

    /// Appends a copy of `slice` (no effect on a shared or borrowed value if
    /// `slice` is empty).
    fn extend_from_slice(&mut self, slice: &[u8]) {
        if slice.is_empty() {
            // keep borrowed or shared values as they are
            return;
        }
        self.reserve(slice.len());
        let len = self.len();
        // SAFETY: unique with room for `slice.len()` more elements; `slice`
        // cannot alias the owned storage, which is uniquely borrowed by `self`
        unsafe {
            self.as_mut_ptr()
                .add(len)
                .copy_from_nonoverlapping(slice.as_ptr(), slice.len());
            self.set_len(len + slice.len());
        }
    }

    /// Resizes to `new_len`, filling with `value` when growing.
    fn resize(&mut self, new_len: usize, value: u8) {
        let len = self.len();
        if new_len <= len {
            self.truncate(new_len);
            return;
        }
        self.reserve(new_len - len);
        // SAFETY: unique with room for `new_len` elements; the new ones are
        // written before the length covers them
        unsafe {
            let tail = self.as_mut_ptr().add(len);
            for i in 0..new_len - len {
                tail.add(i).write(value);
            }
            self.set_len(new_len);
        }
    }

    /// Appends one element.
    #[inline]
    fn push(&mut self, value: u8) {
        // SAFETY: appending one byte cannot break a byte encoding's invariant
        if unsafe { self.push_in_place(value) } {
            return;
        }
        self.extend_from_slice(core::slice::from_ref(&value));
    }

    /// Appends one element when the value is inline or uniquely owned with
    /// room, reading the representation's discriminant once (the `Wide` heap
    /// arm still reads the owner header: uniqueness, capacity, offset, data).
    /// Returns `false` (having changed nothing) when the caller must take the
    /// general path.
    ///
    /// # Safety
    ///
    /// Appending one byte must not break `E`'s invariant.
    #[doc(hidden)]
    unsafe fn push_in_place(&mut self, value: u8) -> bool;

    /// Removes and returns the last element, if any.
    fn pop(&mut self) -> Option<u8> {
        let last = *self.as_slice().last()?;
        self.truncate(self.len() - 1);
        Some(last)
    }

    /// Shortens to `len` elements, keeping the value normalized: a heap
    /// value that fits inline moves inline; otherwise borrowed and heap
    /// values shrink their view in O(1) when the representation allows it.
    fn truncate(&mut self, len: usize) {
        if len >= self.len() {
            return;
        }
        if len == 0 {
            *self = Self::new();
        } else if matches!(self.kind(), Kind::Heap(_)) && len <= <Self as Repr<'a>>::INLINE_CAPACITY
        {
            *self = Self::from_slice(&self.as_slice()[..len]);
        } else if !self.shrink_view(len) {
            self.reserve(0);
            // SAFETY: unique, shrinking keeps elements initialized
            unsafe { self.set_len(len) };
        }
    }

    /// Removes every element.
    #[inline]
    fn clear(&mut self) {
        self.truncate(0);
    }
}

/// Error for heap lengths beyond `ReprOps::MAX_LEN`.
pub(crate) const fn capacity_overflow() -> TryReserveError {
    TryReserveError(crate::thin::TryReserveErrorKind::CapacityOverflow)
}

/// Reads the bits of a word that may hold a pointer, in a const context too.
///
/// The provenance is ignored: the result is only used to test tag bits. In a
/// const context, only values without provenance (inline or borrowed-marker
/// words) can reach this function.
#[inline]
#[cfg_attr(
    not(any(feature = "hip", feature = "tiny")),
    allow(dead_code, reason = "for the representations with tagged words")
)]
pub(crate) const fn word_bits(word: &core::ptr::NonNull<()>) -> usize {
    // SAFETY: a `NonNull<()>` has the size and alignment of a `usize`
    unsafe { *core::ptr::from_ref(word).cast::<usize>() }
}
