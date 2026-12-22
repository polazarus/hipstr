//! Shared heap handle, common to all representations.
//!
//! An [`Owner`] is one tagged word pointing to a reference-counted header.
//! The header is either
//!
//! - **thin**: the elements follow the header in the same allocation
//!   (`header.ptr` is `None`), or
//! - **vec**: the header is boxed separately and points to the buffer of an
//!   adopted [`Vec`] (`header.ptr` is `Some`), which keeps `From<Vec<u8>>` and
//!   [`Owner::into_vec_range`] in O(1).
//!
//! The pointer is tagged with `0b10`: bit 0 is always clear so the word can
//! share its slot with a "low" inline layout, and the word is never zero, which
//! gives the surrounding types a niche. The null owner (the tag alone) is only
//! used by the 3-word representation, to mean "borrowed".

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::marker::PhantomData;
use core::mem::transmute;
use core::ptr::NonNull;

use super::HeapKind;
use crate::backend::{Backend, CounterOps, UpdateResult};
use crate::common::header::{Header, ThinHeader};
use crate::common::tagged_pointer::TaggedPointer;
use crate::thin::{self, TryReserveError};

/// Owner tag.
pub(crate) const TAG: usize = 0b10;

/// Header as seen through an owner, thin or vec.
pub(crate) type VecHeader<B> =
    Header<<B as crate::backend::BackendOps>::Counter, Option<NonNull<u8>>>;

/// Thin vector base with the backend's counter as prefix.
pub(crate) type ThinBase<B> = thin::Base<<B as crate::backend::BackendOps>::Counter>;

/// Shared heap handle (see the module documentation).
///
/// This type is `Copy` on purpose: copying it does **not** touch the counter.
/// Use [`Owner::try_clone`] and [`Owner::release`] for the reference-counting
/// operations.
#[repr(transparent)]
pub(crate) struct Owner<B: Backend>(TaggedPointer<VecHeader<B>, TAG>, PhantomData<B>);

impl<B: Backend> Copy for Owner<B> {}
impl<B: Backend> Clone for Owner<B> {
    fn clone(&self) -> Self {
        *self
    }
}

const _: () = {
    type B = crate::backend::Rc;
    assert!(size_of::<Owner<B>>() == size_of::<usize>());
    assert!(size_of::<Option<Owner<B>>>() == size_of::<usize>());
    assert!(size_of::<ThinBase<B>>() == size_of::<Owner<B>>());
};

impl<B: Backend> Owner<B> {
    /// Null owner, only used as "borrowed" marker by the 3-word representation.
    pub(crate) const NONE: Self = Self(TaggedPointer::NULL, PhantomData);

    /// Wraps a non-empty thin vector.
    ///
    /// The thin vector must have an allocation (non-zero capacity).
    pub(crate) const fn from_thin(thin: ThinBase<B>) -> Self {
        // SAFETY: same tagged-pointer representation; `ThinHeader` and
        // `VecHeader` share their layout, a thin header's `ptr` being zero,
        // i.e. `None`.
        let owner = unsafe { transmute::<ThinBase<B>, Self>(thin) };
        debug_assert!(owner.is_some(), "thin owner must be allocated");
        owner
    }

    /// The thin buffer of a thin owner: the same handle, holding the same
    /// reference.
    pub(crate) fn into_thin(self) -> ThinBase<B> {
        debug_assert!(self.is_some() && self.kind() == HeapKind::Thin);
        // SAFETY: same tagged-pointer representation (see `from_thin`)
        unsafe { transmute::<Self, ThinBase<B>>(self) }
    }

    /// The same adopted vector with the counter of another backend, set to
    /// a fresh (unique) count.
    ///
    /// # Safety
    ///
    /// A unique vec owner, and `ThinBase::<B>::can_recount::<B2::Counter>()`.
    pub(crate) unsafe fn recount_vec<B2: Backend>(self) -> Owner<B2> {
        debug_assert!(self.kind() == HeapKind::Vec && self.is_unique());
        debug_assert!(ThinBase::<B>::can_recount::<B2::Counter>());
        // same prefix size and alignment: same boxed header layout
        let header = self.header_ptr().cast::<VecHeader<B2>>();
        // SAFETY: unique, live header; the old prefix needs no drop
        unsafe {
            (&raw mut (*header.as_ptr()).prefix).write(crate::backend::InitPrefix::init());
        }
        Owner(TaggedPointer::from(header), PhantomData)
    }

    /// Adopts the buffer of a vector, without copying.
    pub(crate) fn from_vec(vec: Vec<u8>) -> Self {
        debug_assert!(vec.capacity() != 0 && size_of::<u8>() != 0);
        Self(TaggedPointer::from(Header::from_vec(vec)), PhantomData)
    }

    /// Allocates a thin owner holding a copy of `slice`.
    pub(crate) fn from_slice(slice: &[u8]) -> Self {
        debug_assert_ne!(slice.len(), 0);
        Self::from_thin(ThinBase::<B>::from_slice_copy(slice))
    }

    /// Allocates a thin owner with room for `capacity` elements.
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure.
    pub(crate) fn try_with_capacity(capacity: usize) -> Result<Self, TryReserveError> {
        debug_assert!(capacity != 0);
        ThinBase::<B>::try_with_capacity(capacity).map(Self::from_thin)
    }

    #[inline]
    pub(crate) const fn is_some(self) -> bool {
        self.0.as_non_null().is_some()
    }

    #[inline]
    pub(crate) const fn is_none(self) -> bool {
        !self.is_some()
    }

    #[inline]
    const fn header_ptr(self) -> NonNull<VecHeader<B>> {
        match self.0.as_non_null() {
            Some(ptr) => ptr,
            None => panic!("null owner"),
        }
    }

    #[inline]
    pub(crate) const fn header(&self) -> &VecHeader<B> {
        // SAFETY: type invariant, a non-null owner points to a live header
        unsafe { self.header_ptr().as_ref() }
    }

    #[inline]
    pub(crate) const fn kind(self) -> HeapKind {
        if self.header().ptr.is_none() {
            HeapKind::Thin
        } else {
            HeapKind::Vec
        }
    }

    /// Pointer to the first element of the owned buffer.
    #[inline]
    pub(crate) const fn data(self) -> NonNull<u8> {
        match self.header().ptr {
            Some(ptr) => ptr,
            // SAFETY: thin header, data follows in the same allocation
            None => unsafe { ThinHeader::<B::Counter>::data(self.header_ptr().cast()) },
        }
    }

    /// The data pointer of a thin owner.
    ///
    /// # Safety
    ///
    /// The owner must be a thin owner (`HeapKind::Thin`), not a `Vec` owner.
    #[inline]
    pub(crate) unsafe fn thin_data(self) -> NonNull<u8> {
        debug_assert!(matches!(self.kind(), HeapKind::Thin));
        // SAFETY: thin header, data follows in the same allocation
        unsafe { ThinHeader::<B::Counter>::data(self.header_ptr().cast()) }
    }

    #[inline]
    pub(crate) const fn len(self) -> usize {
        self.header().len
    }

    #[inline]
    pub(crate) const fn capacity(self) -> usize {
        self.header().cap
    }

    /// The owned elements (the full buffer, not a slice of it).
    #[inline]
    pub(crate) const fn as_slice<'a>(self) -> &'a [u8] {
        // SAFETY: type invariant, the first `len` elements are initialized
        unsafe { core::slice::from_raw_parts(self.data().as_ptr(), self.len()) }
    }

    #[inline]
    pub(crate) fn is_unique(self) -> bool {
        self.header().prefix.is_unique()
    }

    /// Sets the length of the owned buffer.
    ///
    /// # Safety
    ///
    /// The owner must be unique, `len <= capacity` and the elements initialized.
    #[inline]
    pub(crate) const unsafe fn set_len(self, len: usize) {
        debug_assert!(len <= self.capacity());
        // SAFETY: precondition, unique access
        unsafe {
            (*self.header_ptr().as_ptr()).len = len;
        }
    }

    /// Increments the reference count and returns a new handle.
    ///
    /// Returns `None` if the count cannot be incremented and the backend asks
    /// for a deep copy instead (e.g. [`Unique`](crate::backend::Unique)).
    ///
    /// # Panics
    ///
    /// Panics on counter overflow for backends that panic on overflow.
    #[inline]
    pub(crate) fn try_clone(self) -> Option<Self> {
        match self.header().prefix.incr() {
            UpdateResult::Done => Some(self),
            UpdateResult::Overflow if B::PANIC_ON_OVERFLOW => {
                panic!("reference count overflow")
            }
            UpdateResult::Overflow => None,
        }
    }

    /// Decrements the reference count, freeing the allocation(s) on the last
    /// release.
    ///
    /// # Safety
    ///
    /// The handle must not be used afterwards.
    #[inline]
    pub(crate) unsafe fn release(self) {
        let header = self.header();
        if header.prefix.is_unique() || header.prefix.decr() == UpdateResult::Overflow {
            // SAFETY: last handle
            unsafe { self.free() }
        }
    }

    /// Frees the allocation(s), regardless of the count.
    ///
    /// # Safety
    ///
    /// Must be the last handle, which is not used afterwards.
    #[inline]
    unsafe fn free(self) {
        match self.kind() {
            HeapKind::Thin => {
                // SAFETY: a thin owner is a `ThinBase` with the same
                // representation (one tagged header pointer)
                let mut thin = unsafe { transmute::<Self, ThinBase<B>>(self) };
                // SAFETY: last handle; elements are `Copy`, nothing to drop
                unsafe { thin.drop_container() }
            }
            HeapKind::Vec => {
                // SAFETY: last handle, the header was boxed by `Header::from_vec`
                let header = unsafe { Box::from_raw(self.header_ptr().as_ptr()) };
                let ptr = header.ptr.unwrap();
                // SAFETY: rebuilds the adopted vector, length 0 since `u8: Copy`
                drop(unsafe { Vec::from_parts(ptr, 0, header.cap) });
            }
        }
    }

    /// Converts the `len` elements from `start` on into a vector: reusing
    /// the buffer of a unique vec owner (the elements moved to the front if
    /// needed, then truncated), otherwise by copying only those.
    pub(crate) fn into_vec_range(self, start: usize, len: usize) -> Vec<u8> {
        debug_assert!(start + len <= self.len());
        if self.kind() == HeapKind::Vec && self.is_unique() {
            // SAFETY: unique vec owner, the header was boxed by `Header::from_vec`
            let header = unsafe { Box::from_raw(self.header_ptr().as_ptr()) };
            // SAFETY: rebuilds the adopted vector with its current length
            let mut vec = unsafe { Vec::from_parts(header.ptr.unwrap(), header.len, header.cap) };
            vec.copy_within(start..start + len, 0);
            vec.truncate(len);
            vec
        } else {
            let vec = self.as_slice()[start..start + len].to_vec();
            // SAFETY: the handle is consumed
            unsafe { self.release() };
            vec
        }
    }

    /// Shrinks the buffer to about `target` elements (`len <= target`).
    ///
    /// # Errors
    ///
    /// If the allocator fails (thin buffers); the buffer is then unchanged.
    ///
    /// # Panics
    ///
    /// Never: a vec header always has a pointer.
    ///
    /// # Safety
    ///
    /// The owner must be unique. The handle may move: the caller must store
    /// the updated `self` back.
    pub(crate) unsafe fn try_shrink(&mut self, target: usize) -> Result<(), TryReserveError> {
        debug_assert!(self.len() <= target);
        match self.kind() {
            HeapKind::Thin => {
                // SAFETY: same representation, unique access
                let thin = unsafe { &mut *core::ptr::from_mut(self).cast::<ThinBase<B>>() };
                // SAFETY: `target >= len`
                unsafe { thin.try_realloc(target) }
            }
            HeapKind::Vec => {
                let mut header = self.header_ptr();
                // SAFETY: unique access to a vec header
                let header = unsafe { header.as_mut() };
                // SAFETY: rebuilds the adopted vector temporarily
                let mut vec =
                    unsafe { Vec::from_parts(header.ptr.unwrap(), header.len, header.cap) };
                vec.shrink_to(target);
                // `into_parts` hands the allocation back without dropping it
                let (ptr, len, cap) = vec.into_parts();
                header.ptr = Some(ptr);
                header.len = len;
                header.cap = cap;
                Ok(())
            }
        }
    }

    /// Ensures room for `required` elements in total; `exact` asks for no
    /// more than that, otherwise the capacity grows geometrically.
    ///
    /// # Errors
    ///
    /// On capacity overflow or allocation failure; the buffer is then
    /// unchanged.
    ///
    /// An adopted vector is not grown: it is moved to a new thin buffer.
    ///
    /// # Safety
    ///
    /// The owner must be unique, and `required` more than its capacity. The
    /// handle may move: the caller must store the updated `self` back.
    pub(crate) unsafe fn try_grow(
        &mut self,
        required: usize,
        exact: bool,
    ) -> Result<(), TryReserveError> {
        debug_assert!(required > self.capacity());
        match self.kind() {
            HeapKind::Thin => {
                // SAFETY: same representation, unique access
                let thin = unsafe { &mut *core::ptr::from_mut(self).cast::<ThinBase<B>>() };
                if exact {
                    // SAFETY: `required > capacity >= len`
                    unsafe { thin.try_realloc(required) }
                } else {
                    thin.try_reserve(required - thin.len())
                }
            }
            HeapKind::Vec => {
                // thin buffers are preferred: the adopted vector is not grown
                // in place but moved to a thin buffer (one allocation, data
                // next to the header), at the cost of the copy a realloc may
                // do anyway
                let capacity = if exact {
                    required
                } else {
                    required.max(self.capacity().saturating_mul(2))
                };
                let mut thin = ThinBase::<B>::try_with_capacity(capacity)?;
                let len = self.len();
                // SAFETY: fresh buffer with room for `len` elements,
                // which cannot overlap the vector's
                unsafe {
                    thin.as_mut_ptr()
                        .copy_from_nonoverlapping(self.data().as_ptr(), len);
                    thin.set_len(len);
                }
                let old = core::mem::replace(self, Self::from_thin(thin));
                // SAFETY: unique, the last handle to the vector, not used again
                unsafe { old.free() };
                Ok(())
            }
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::backend::Rc;

    #[test]
    #[allow(clippy::clone_on_copy, reason = "covers the impl")]
    fn clone_is_a_copy() {
        let o = Owner::<Rc>::from_slice(b"abc");
        assert_eq!(o.clone().as_slice(), b"abc");
        // SAFETY: the only handle
        unsafe { o.release() };
    }

    #[test]
    #[should_panic(expected = "null owner")]
    fn null_header() {
        let _ = Owner::<Rc>::NONE.header_ptr();
    }

    #[test]
    #[should_panic(expected = "reference count overflow")]
    fn count_overflow() {
        // on the stack, so that the panic leaks nothing
        let mut header = VecHeader::<Rc> {
            prefix: crate::backend::Count(core::cell::Cell::new(usize::MAX - 1)),
            ptr: None,
            cap: 0,
            len: 0,
        };
        let o = Owner::<Rc>(NonNull::from(&mut header).into(), PhantomData);
        let _ = o.try_clone();
    }
}
