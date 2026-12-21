//! The `Vec<u8>` API of the byte string families ([`HipBytes`](crate::HipBytes)
//! and, with the `bstr` feature, [`HipBStr`](crate::HipBStr), in every size).
//!
//! Mutating methods copy borrowed or shared values first (copy-on-write).
//! Methods that may leave the content unchanged (`retain`, `dedup`, …) keep
//! borrowed or shared values as they are when nothing is removed. `pop_if`
//! runs its predicate on a local copy of the last byte: if the predicate
//! accepts, the byte is removed (or the mutation returned) without a
//! copy-on-write copy; normalizing a shortened heap value inline or a shared
//! one-word value may still copy. If it rejects without modifying the byte,
//! the value is untouched; only a rejected predicate that modified the byte
//! copies a borrowed or shared value to keep the modification, as `Vec::pop_if`
//! does.

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::fmt;
use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::mem::MaybeUninit;
use core::ops::RangeBounds;

use crate::buf::{Buf, RawDrain};
use crate::enc::Unconstrained;
use crate::hip::Hip;
use crate::hip_mut::HipMut;
use crate::slice::range_or_panic;

/// Restores the value when a compaction stops early (a panic in the
/// predicate): the unprocessed bytes are moved next to the kept prefix.
struct Compact<'g, B: Buf<E: Unconstrained>> {
    buf: &'g mut B,
    read: usize,
    write: usize,
    len: usize,
}
impl<B: Buf<E: Unconstrained>> Drop for Compact<'_, B> {
    fn drop(&mut self) {
        if self.read != self.write {
            // SAFETY: no invariant
            unsafe {
                let bytes = self.buf.bytes_mut();
                bytes.copy_within(self.read..self.len, self.write);
                self.buf.truncate_bytes(self.len - (self.read - self.write));
            }
        }
    }
}

impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> Hip<E, R> {
    /// Creates a value of `length` bytes, the byte at index `i` being `f(i)`
    /// (see `Vec::from_fn`).
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let b = HipBytes::from_fn(4, |i| i as u8 * 2);
    /// assert_eq!(b, [0, 2, 4, 6]);
    /// ```
    pub fn from_fn(length: usize, f: impl FnMut(usize) -> u8) -> Self {
        let mut repr = R::new();
        repr.reserve(length);
        (0..length).map(f).for_each(|b| repr.push(b));
        // SAFETY: no invariant
        unsafe { Self::from_repr(repr) }
    }

    /// Extracts a mutable slice of the entire `HipBytes` if possible.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut s = HipBytes::from(b"foo");
    /// let slice = s.as_mut_slice().unwrap();
    /// slice.copy_from_slice(b"bar");
    /// assert_eq!(b"bar", slice);
    /// ```
    #[inline]
    pub fn as_mut_slice(&mut self) -> Option<&mut [u8]> {
        if self.repr().is_unique() {
            Some(self.to_mut_slice())
        } else {
            None
        }
    }

    /// Extracts a mutable slice of the entire `HipBytes` changing the
    /// representation (and thus _potentially reallocating_) if the current
    /// representation cannot be mutated.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut s = HipBytes::borrowed(b"foo");
    /// let slice = s.to_mut_slice(); // change the representation to inline
    /// slice.copy_from_slice(b"bar");
    /// assert_eq!(b"bar", slice);
    /// ```
    #[inline]
    #[allow(
        clippy::wrong_self_convention,
        reason = "same name as on the current types"
    )]
    pub fn to_mut_slice(&mut self) -> &mut [u8] {
        self.raw_mut()
    }

    /// Appends all bytes of the slice.
    #[inline]
    pub fn extend_from_slice(&mut self, addition: &[u8]) {
        // SAFETY: no invariant
        unsafe { self.push_bytes(addition) }
    }

    /// The spare capacity: empty if the value is borrowed or shared (writing
    /// would need a copy first; call `reserve` or `to_mut_slice` to make it
    /// uniquely owned).
    #[inline]
    pub fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<u8>] {
        if !self.repr().is_unique() {
            return &mut [];
        }
        // SAFETY: no invariant on bytes
        let repr = unsafe { self.repr_mut() };
        repr.reserve(0);
        let (len, cap) = (repr.len(), repr.capacity());
        // SAFETY: unique after `reserve`, `cap - len` slots after the elements
        unsafe { core::slice::from_raw_parts_mut(repr.as_mut_ptr().add(len).cast(), cap - len) }
    }

    /// Sets the length.
    ///
    /// # Safety
    ///
    /// Shrinking is always allowed (O(1) for borrowed and shared values). When
    /// growing, `new_len` must not exceed [`capacity`](Self::capacity), the
    /// bytes up to `new_len` must be initialized, and the value must be inline
    /// or uniquely owned (e.g. after writing through
    /// [`spare_capacity_mut`](Self::spare_capacity_mut)).
    #[inline]
    pub unsafe fn set_len(&mut self, new_len: usize) {
        if new_len <= self.bytes().len() {
            // SAFETY: no invariant
            unsafe { self.truncate_bytes(new_len) };
        } else {
            debug_assert!(
                self.repr().is_unique(),
                "growing a borrowed or shared value"
            );
            // SAFETY: precondition
            unsafe { self.repr_mut().set_len(new_len) }
        }
    }

    /// Mutable bytes, copying first if borrowed or shared.
    #[inline]
    fn raw_mut(&mut self) -> &mut [u8] {
        // SAFETY: no invariant
        unsafe { self.bytes_mut() }
    }

    /// Inserts a byte at `index`, shifting the following ones to the right.
    ///
    /// # Panics
    ///
    /// Panics if `index > len`.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"ac");
    /// b.insert(1, b'b');
    /// assert_eq!(b, b"abc");
    /// ```
    #[track_caller]
    pub fn insert(&mut self, index: usize, element: u8) {
        ops::insert(self, index, element);
    }

    /// Inserts a byte at `index` and returns a mutable reference to it.
    ///
    /// # Panics
    ///
    /// Panics if `index > len`.
    #[track_caller]
    pub fn insert_mut(&mut self, index: usize, element: u8) -> &mut u8 {
        ops::insert_mut(self, index, element)
    }

    /// Appends a byte and returns a mutable reference to it.
    pub fn push_mut(&mut self, value: u8) -> &mut u8 {
        ops::push_mut(self, value)
    }

    /// Removes and returns the byte at `index`, shifting the following ones
    /// to the left.
    ///
    /// # Panics
    ///
    /// Panics if `index >= len`.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"abc");
    /// assert_eq!(b.remove(1), b'b');
    /// assert_eq!(b, b"ac");
    /// ```
    #[track_caller]
    pub fn remove(&mut self, index: usize) -> u8 {
        ops::remove(self, index)
    }

    /// Removes the byte at `index` and returns it, replacing it by the last
    /// byte (O(1), does not preserve the order).
    ///
    /// # Panics
    ///
    /// Panics if `index >= len`.
    #[track_caller]
    pub fn swap_remove(&mut self, index: usize) -> u8 {
        ops::swap_remove(self, index)
    }

    /// Removes and returns the last byte if `predicate` returns `true` for it.
    pub fn pop_if(&mut self, predicate: impl FnOnce(&mut u8) -> bool) -> Option<u8> {
        ops::pop_if(self, predicate)
    }

    /// Keeps the bytes for which `f` returns `true`, in order.
    ///
    /// Borrowed and shared values are not copied when every byte is kept.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"a1b2c3");
    /// b.retain(|b| b.is_ascii_alphabetic());
    /// assert_eq!(b, b"abc");
    /// ```
    pub fn retain(&mut self, f: impl FnMut(&u8) -> bool) {
        ops::retain(self, f);
    }

    /// Keeps the bytes for which `f` returns `true`, in order, giving `f`
    /// mutable access.
    pub fn retain_mut(&mut self, f: impl FnMut(&mut u8) -> bool) {
        ops::retain_mut(self, f);
    }

    /// Removes consecutive repeated bytes.
    ///
    /// Borrowed and shared values are not copied when there is no repeat.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"aabbbca");
    /// b.dedup();
    /// assert_eq!(b, b"abca");
    /// ```
    pub fn dedup(&mut self) {
        ops::dedup(self);
    }

    /// Removes consecutive bytes that map to the same key.
    pub fn dedup_by_key<K: PartialEq>(&mut self, mut key: impl FnMut(&mut u8) -> K) {
        ops::dedup_by(self, |a, b| key(a) == key(b));
    }

    /// Removes consecutive bytes for which `same_bucket(current, previous)`
    /// returns `true` (`previous` is the last byte kept).
    pub fn dedup_by(&mut self, same_bucket: impl FnMut(&mut u8, &mut u8) -> bool) {
        ops::dedup_by(self, same_bucket);
    }

    /// Resizes to `new_len`, filling with `value` when growing.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"ab");
    /// b.resize(4, b'!');
    /// assert_eq!(b, b"ab!!");
    /// b.resize(1, 0);
    /// assert_eq!(b, b"a");
    /// ```
    pub fn resize(&mut self, new_len: usize, value: u8) {
        ops::resize(self, new_len, value);
    }

    /// Resizes to `new_len`, filling with the results of `f` when growing.
    pub fn resize_with(&mut self, new_len: usize, f: impl FnMut() -> u8) {
        ops::resize_with(self, new_len, f);
    }

    /// Appends a copy of the bytes in `src`.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"abc");
    /// b.extend_from_within(..2);
    /// assert_eq!(b, b"abcab");
    /// ```
    #[track_caller]
    pub fn extend_from_within(&mut self, src: impl RangeBounds<usize>) {
        ops::extend_from_within(self, src);
    }

    /// Splits in two at `at`: `self` keeps `[0, at)` and the rest is
    /// returned.
    ///
    /// # Panics
    ///
    /// Panics if `at > len`.
    #[track_caller]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    pub fn split_off(&mut self, at: usize) -> Self {
        let len = self.bytes().len();
        assert!(
            at <= len,
            "`at` split index (is {at}) should be <= len (is {len})"
        );
        // SAFETY: no invariant
        let tail = unsafe { Self::from_repr(self.repr().split_tail(at)) };
        // SAFETY: no invariant
        unsafe { self.truncate_bytes(at) };
        tail
    }

    /// Moves all the bytes of `other` to the end of `self`, leaving `other`
    /// empty (see `Vec::append`).
    ///
    /// `other` is any byte vector: a `Vec<u8>`, a byte value of any size,
    /// backend or byte encoding, or a guard (see [`ByteVec`]). When `self` is
    /// empty and `other`'s bytes do not fit inline, `other`'s buffer moves
    /// over instead of being copied, whenever `self`'s representation can
    /// hold it: a vector is adopted, and a value
    /// is moved (changing backend in place when unique). A borrowed `other`
    /// is copied.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::{HipBytes, SmallBytes};
    /// let mut b = HipBytes::from(b"ab");
    /// let mut v = b"cd".to_vec();
    /// let mut s = SmallBytes::from(b"ef");
    /// b.append(&mut v);
    /// b.append(&mut s);
    /// assert_eq!(b, b"abcdef");
    /// assert!(v.is_empty() && s.is_empty());
    /// ```
    pub fn append<V: ByteVec + ?Sized>(&mut self, other: &mut V) {
        // bytes that fit inline are copied: cheaper than moving a buffer
        if self.bytes().is_empty() && other.appended_bytes().len() > R::INLINE_CAPACITY {
            // SAFETY: no invariant
            *self = unsafe { Self::from_repr(other.take_repr()) };
        } else {
            self.extend_from_slice_inner(other.appended_bytes());
            other.clear_appended();
        }
    }

    #[inline]
    fn extend_from_slice_inner(&mut self, bytes: &[u8]) {
        // SAFETY: no invariant
        unsafe { self.push_bytes(bytes) }
    }

    /// Removes the bytes in `range`, returning them as an iterator.
    ///
    /// The bytes are removed when the iterator is dropped, even if it is not
    /// fully consumed. If it is leaked (e.g. with `mem::forget`), the value
    /// is left unchanged.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"abcdef");
    /// let drained: Vec<u8> = b.drain(1..3).collect();
    /// assert_eq!(drained, b"bc");
    /// assert_eq!(b, b"adef");
    /// ```
    #[track_caller]
    pub fn drain(&mut self, range: impl RangeBounds<usize>) -> Drain<'_, 'a, E, R> {
        Drain {
            raw: drain(self, range),
            borrow: PhantomData,
        }
    }

    /// Replaces the bytes in `range` by those of `replace_with`, returning
    /// the removed bytes as an iterator.
    ///
    /// The replacement happens when the iterator is dropped.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"abcdef");
    /// let removed: Vec<u8> = b.splice(1..3, *b"XYZ").collect();
    /// assert_eq!(removed, b"bc");
    /// assert_eq!(b, b"aXYZdef");
    /// ```
    #[track_caller]
    pub fn splice<I: IntoIterator<Item = u8>>(
        &mut self,
        range: impl RangeBounds<usize>,
        replace_with: I,
    ) -> Splice<'_, 'a, E, R, I::IntoIter> {
        Splice {
            raw: splice(self, range, replace_with),
            borrow: PhantomData,
        }
    }

    /// Removes and yields the bytes in `range` for which `filter` returns
    /// `true`, keeping the others in order.
    ///
    /// Bytes not yet visited when the iterator is dropped are kept. If the
    /// iterator is leaked after yielding some items, the value is left
    /// partially compacted with its original length and unspecified contents.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"a1b2c3");
    /// let digits: Vec<u8> = b.extract_if(.., |b| b.is_ascii_digit()).collect();
    /// assert_eq!(digits, b"123");
    /// assert_eq!(b, b"abc");
    /// ```
    #[track_caller]
    pub fn extract_if<F: FnMut(&mut u8) -> bool>(
        &mut self,
        range: impl RangeBounds<usize>,
        filter: F,
    ) -> ExtractIf<'_, 'a, E, R, F> {
        ExtractIf {
            raw: extract_if(self, range, filter),
            borrow: PhantomData,
        }
    }

    /// Converts into a boxed slice (copying unless the value uniquely owns an
    /// adopted buffer of the exact size).
    #[must_use]
    pub fn into_boxed_slice(self) -> Box<[u8]> {
        self.into_repr().into_vec().into_boxed_slice()
    }

    /// Leaks the bytes, returning a mutable reference to them (see
    /// `Vec::leak`).
    #[must_use]
    pub fn leak<'b>(self) -> &'b mut [u8] {
        self.into_repr().into_vec().leak()
    }
}

/// The splicing core: drains, then inserts the replacement on drop.
struct RawSplice<'g, B: Buf<E: Unconstrained>, I: Iterator<Item = u8>> {
    drain: RawDrain<'g, B>,
    replace_with: I,
}

impl<B: Buf<E: Unconstrained>, I: Iterator<Item = u8>> Drop for RawSplice<'_, B, I> {
    fn drop(&mut self) {
        /// Replacements up to this length are collected on the stack.
        const STACK: usize = 64;

        let mut stack = [0u8; STACK];
        let mut len = 0;
        let mut heap: Option<Vec<u8>> = None;
        for b in self.replace_with.by_ref() {
            if let Some(heap) = &mut heap {
                heap.push(b);
            } else if len < STACK {
                stack[len] = b;
                len += 1;
            } else {
                let mut spill = Vec::with_capacity(2 * STACK);
                spill.extend_from_slice(&stack);
                spill.push(b);
                heap = Some(spill);
            }
        }
        let replacement = heap.as_deref().unwrap_or(&stack[..len]);
        self.drain.finish(replacement);
    }
}

/// The extracting core: moves the kept bytes down as it goes, and the
/// unvisited ones next to them on drop.
struct RawExtractIf<'g, B: Buf<E: Unconstrained>, F: FnMut(&mut u8) -> bool> {
    buf: &'g mut B,
    /// Whether the storage was made unique (on the first `next`: once, and
    /// only if iterated). The pointer is not cached: inline bytes live in the
    /// value, and moving the iterator retags the reference, invalidating
    /// pointers derived before.
    unshared: bool,
    read: usize,
    write: usize,
    end: usize,
    len: usize,
    filter: F,
}

impl<B: Buf<E: Unconstrained>, F: FnMut(&mut u8) -> bool> RawExtractIf<'_, B, F> {
    fn next(&mut self) -> Option<u8> {
        if self.read == self.end {
            return None;
        }
        if !self.unshared {
            self.buf.reserve(0);
            self.unshared = true;
        }
        // SAFETY: unique (see `unshared`), no invariant on bytes; derived
        // afresh, valid for this call (`filter` cannot reach the value)
        let bytes = unsafe { self.buf.as_mut_ptr() };
        while self.read < self.end {
            // SAFETY: `write <= read < end <= len` bytes, unique
            unsafe {
                let mut b = bytes.add(self.read).read();
                let take = (self.filter)(&mut b);
                bytes.add(self.read).write(b);
                self.read += 1;
                if take {
                    return Some(b);
                }
                bytes.add(self.write).write(b);
            }
            self.write += 1;
        }
        None
    }
}

impl<B: Buf<E: Unconstrained>, F: FnMut(&mut u8) -> bool> Drop for RawExtractIf<'_, B, F> {
    fn drop(&mut self) {
        if self.read != self.write {
            // SAFETY: no invariant
            unsafe {
                self.buf
                    .bytes_mut()
                    .copy_within(self.read..self.len, self.write);
                self.buf.truncate_bytes(self.len - (self.read - self.write));
            }
        }
    }
}

/// Public draining, splicing and extracting iterators over a core.
macro_rules! byte_iterators {
    (
        owner: $owner:literal,
        lifetimes: [$($lt:lifetime),*],
        buf: $buf:ty,
        drain: $drain:ident,
        splice: $splice:ident,
        extract_if: $extract:ident $(,)?
    ) => {
        #[doc = concat!("Draining iterator returned by [`", $owner, "::drain`] on byte strings.")]
        #[doc = ""]
        #[doc = "Yields `u8`s from the front or from the back (it is an `ExactSizeIterator`"]
        #[doc = "and a `DoubleEndedIterator`), and removes the range from the value when"]
        #[doc = "dropped, even if it was not fully consumed; leaking it (`mem::forget`)"]
        #[doc = "leaves the value unchanged. [`as_slice`](Self::as_slice) is the bytes not"]
        #[doc = "yet yielded."]
        pub struct $drain<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> {
            raw: RawDrain<'g, $buf>,
            borrow: PhantomData<&'a ()>,
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> $drain<$($lt,)* 'a, E, R> {
            /// The bytes not yet yielded.
            #[must_use]
            pub fn as_slice(&self) -> &[u8] {
                self.raw.as_slice()
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> AsRef<[u8]> for $drain<$($lt,)* 'a, E, R> {
            fn as_ref(&self) -> &[u8] {
                self.as_slice()
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> fmt::Debug for $drain<$($lt,)* 'a, E, R> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_tuple("Drain").field(&self.as_slice()).finish()
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> Iterator for $drain<$($lt,)* 'a, E, R> {
            type Item = u8;

            #[inline]
            fn next(&mut self) -> Option<u8> {
                self.raw.next()
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                let n = self.raw.as_slice().len();
                (n, Some(n))
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> DoubleEndedIterator
            for $drain<$($lt,)* 'a, E, R>
        {
            #[inline]
            fn next_back(&mut self) -> Option<u8> {
                self.raw.next_back()
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> ExactSizeIterator
            for $drain<$($lt,)* 'a, E, R>
        {
        }
        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> FusedIterator
            for $drain<$($lt,)* 'a, E, R>
        {
        }

        #[doc = concat!("Splicing iterator returned by [`", $owner, "::splice`] on byte strings.")]
        #[doc = ""]
        #[doc = "Yields the `u8`s the call removed; the replacement is inserted when the"]
        #[doc = "iterator is dropped, so leaking it leaves the value unchanged."]
        #[doc = "`DoubleEndedIterator` and `ExactSizeIterator`."]
        pub struct $splice<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, I: Iterator<Item = u8>> {
            raw: RawSplice<'g, $buf, I>,
            borrow: PhantomData<&'a ()>,
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, I: Iterator<Item = u8> + fmt::Debug>
            fmt::Debug for $splice<$($lt,)* 'a, E, R, I>
        {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct("Splice")
                    .field("drain", &format_args!("Drain({:?})", self.raw.drain.as_slice()))
                    .field("replace_with", &self.raw.replace_with)
                    .finish()
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, I: Iterator<Item = u8>> Iterator
            for $splice<$($lt,)* 'a, E, R, I>
        {
            type Item = u8;

            #[inline]
            fn next(&mut self) -> Option<u8> {
                self.raw.drain.next()
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                let n = self.raw.drain.as_slice().len();
                (n, Some(n))
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, I: Iterator<Item = u8>>
            DoubleEndedIterator for $splice<$($lt,)* 'a, E, R, I>
        {
            #[inline]
            fn next_back(&mut self) -> Option<u8> {
                self.raw.drain.next_back()
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, I: Iterator<Item = u8>>
            ExactSizeIterator for $splice<$($lt,)* 'a, E, R, I>
        {
        }

        #[doc = concat!("Extracting iterator returned by [`", $owner, "::extract_if`] on byte strings.")]
        #[doc = ""]
        #[doc = "Yields the `u8`s in the range for which the filter returned `true`,"]
        #[doc = "removing them as it goes. The bytes it has not reached when dropped are"]
        #[doc = "kept, in order."]
        #[doc = ""]
        #[doc = "If leaked after yielding some items, the value is left partially"]
        #[doc = "compacted with its original length; its contents are unspecified."]
        pub struct $extract<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, F: FnMut(&mut u8) -> bool> {
            raw: RawExtractIf<'g, $buf, F>,
            borrow: PhantomData<&'a ()>,
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, F: FnMut(&mut u8) -> bool> fmt::Debug
            for $extract<$($lt,)* 'a, E, R, F>
        {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let raw = &self.raw;
                f.debug_struct("ExtractIf")
                    .field("remaining", &&raw.buf.bytes()[raw.read..raw.end])
                    .finish_non_exhaustive()
            }
        }

        impl<$($lt,)* 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>, F: FnMut(&mut u8) -> bool> Iterator
            for $extract<$($lt,)* 'a, E, R, F>
        {
            type Item = u8;

            #[inline]
            fn next(&mut self) -> Option<u8> {
                self.raw.next()
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                (0, Some(self.raw.end - self.raw.read))
            }
        }
    };
}

byte_iterators! {
    owner: "Hip",
    lifetimes: ['g],
    buf: Hip<E, R>,
    drain: Drain,
    splice: Splice,
    extract_if: ExtractIf,
}

byte_iterators! {
    owner: "HipMut",
    lifetimes: ['g, 'h],
    buf: HipMut<'h, 'a, E, R>,
    drain: DrainMut,
    splice: SpliceMut,
    extract_if: ExtractIfMut,
}

/// Draining.
#[track_caller]
fn drain<B: Buf<E: Unconstrained>>(buf: &mut B, range: impl RangeBounds<usize>) -> RawDrain<'_, B> {
    let range = range_or_panic(range, buf.bytes().len());
    // SAFETY: in bounds, no invariant
    unsafe { RawDrain::new(buf, range) }
}

#[track_caller]
fn splice<B: Buf<E: Unconstrained>, I: IntoIterator<Item = u8>>(
    buf: &mut B,
    range: impl RangeBounds<usize>,
    replace_with: I,
) -> RawSplice<'_, B, I::IntoIter> {
    RawSplice {
        drain: drain(buf, range),
        replace_with: replace_with.into_iter(),
    }
}

#[track_caller]
fn extract_if<B: Buf<E: Unconstrained>, F: FnMut(&mut u8) -> bool>(
    buf: &mut B,
    range: impl RangeBounds<usize>,
    filter: F,
) -> RawExtractIf<'_, B, F> {
    let len = buf.bytes().len();
    let range = range_or_panic(range, len);
    RawExtractIf {
        buf,
        unshared: false,
        read: range.start,
        write: range.start,
        end: range.end,
        len,
        filter,
    }
}

/// A byte vector that [`Hip::append`] and [`HipMut::append`] can empty into a
/// value: a `Vec<u8>`, a byte [`Hip`] of any representation and backend
/// ([`HipBytes`], `SmallBytes`, `HipBStr`, …), or another byte guard.
///
/// This is an **opaque marker bound** for `append`: its operations are
/// crate-internal (they live in a private supertrait), so external code can
/// only pass a value to `append`, not inspect or move its bytes itself.
/// Sealed: implemented by the crate only.
///
/// The operations cannot be called from outside the crate:
///
/// ```compile_fail
/// use hipstr::bytes::ByteVec;
/// fn bytes_len<V: ByteVec>(v: &V) -> usize {
///     v.appended_bytes().len()
/// }
/// ```
///
/// ```compile_fail
/// use hipstr::bytes::ByteVec;
/// fn take<V: ByteVec>(v: &mut V) {
///     let _ = v.take_repr::<hipstr::Wide<'static, hipstr::Arc>>();
/// }
/// ```
///
#[doc = hip_bytes!()]
pub trait ByteVec: sealed::ByteVec + ByteVecOps {}

/// The operations [`ByteVec`] exposes to the crate (not public API).
pub(crate) trait ByteVecOps {
    /// The bytes.
    fn appended_bytes(&self) -> &[u8];

    /// Empties the vector.
    fn clear_appended(&mut self);

    /// Takes the bytes out as a representation, leaving the vector empty:
    /// the buffer moves when `R` can hold it (a vector is adopted, a value
    /// changes representation or backend in place when unique), it is copied
    /// otherwise.
    fn take_repr<'r, R: crate::repr::ReprOps<'r>>(&mut self) -> R;
}

/// Seals [`ByteVec`].
mod sealed {
    pub trait ByteVec {}
}

impl sealed::ByteVec for Vec<u8> {}
impl ByteVec for Vec<u8> {}
impl ByteVecOps for Vec<u8> {
    #[inline]
    fn appended_bytes(&self) -> &[u8] {
        self
    }

    #[inline]
    fn clear_appended(&mut self) {
        self.clear();
    }

    #[inline]
    fn take_repr<'r, R: crate::repr::ReprOps<'r>>(&mut self) -> R {
        R::from_vec(core::mem::take(self))
    }
}

impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> sealed::ByteVec for Hip<E, R> {}
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> ByteVec for Hip<E, R> {}
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> ByteVecOps for Hip<E, R> {
    #[inline]
    fn appended_bytes(&self) -> &[u8] {
        self.bytes()
    }

    #[inline]
    fn clear_appended(&mut self) {
        self.clear();
    }

    fn take_repr<'r, R2: crate::repr::ReprOps<'r>>(&mut self) -> R2 {
        // the lifetime goes (`'a` and `'r` are unrelated): a borrowed value
        // is copied, any other moves
        let owned = core::mem::take(self).into_repr().into_owned();
        #[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
        return crate::repr::parts::from_owned(crate::repr::parts::convert::<R::Owned, R2::Owned>(
            owned,
        ));
        // no representation is compiled in, so no `Repr` type exists
        #[cfg(not(any(feature = "hip", feature = "small", feature = "tiny")))]
        {
            drop(owned);
            unreachable!("no representation")
        }
    }
}

impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> sealed::ByteVec for HipMut<'_, 'a, E, R> {}
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> ByteVec for HipMut<'_, 'a, E, R> {}
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> ByteVecOps for HipMut<'_, 'a, E, R> {
    #[inline]
    fn appended_bytes(&self) -> &[u8] {
        self.bytes()
    }

    #[inline]
    fn clear_appended(&mut self) {
        self.clear();
    }

    fn take_repr<'r, R2: crate::repr::ReprOps<'r>>(&mut self) -> R2 {
        self.with_hip(ByteVecOps::take_repr)
    }
}

/// The byte-string operations, once for [`Hip`] and [`HipMut`] (see
/// [`Buf`]).
pub(crate) mod ops {
    use core::ops::RangeBounds;

    use super::Compact;
    use crate::buf::Buf;
    use crate::enc::Unconstrained;
    use crate::slice::range_or_panic;

    #[track_caller]
    pub(crate) fn insert<B: Buf<E: Unconstrained>>(b: &mut B, index: usize, element: u8) {
        let len = b.bytes().len();
        assert!(
            index <= len,
            "insertion index (is {index}) should be <= len (is {len})"
        );
        // SAFETY: no invariant, in bounds
        unsafe { b.splice_bytes(index..index, &[element]) };
    }

    #[track_caller]
    pub(crate) fn insert_mut<B: Buf<E: Unconstrained>>(
        b: &mut B,
        index: usize,
        element: u8,
    ) -> &mut u8 {
        insert(b, index, element);
        // SAFETY: no invariant
        let bytes = unsafe { b.bytes_mut() };
        &mut bytes[index]
    }

    pub(crate) fn push_mut<B: Buf<E: Unconstrained>>(b: &mut B, value: u8) -> &mut u8 {
        let len = b.bytes().len();
        // SAFETY: no invariant
        unsafe {
            b.push_byte(value);
            &mut b.bytes_mut()[len]
        }
    }

    #[track_caller]
    pub(crate) fn remove<B: Buf<E: Unconstrained>>(b: &mut B, index: usize) -> u8 {
        let len = b.bytes().len();
        assert!(
            index < len,
            "removal index (is {index}) should be < len (is {len})"
        );
        let value = b.bytes()[index];
        // SAFETY: no invariant, in bounds
        unsafe { b.splice_bytes(index..index + 1, &[]) };
        value
    }

    #[track_caller]
    pub(crate) fn swap_remove<B: Buf<E: Unconstrained>>(b: &mut B, index: usize) -> u8 {
        let len = b.bytes().len();
        assert!(
            index < len,
            "swap_remove index (is {index}) should be < len (is {len})"
        );
        // SAFETY: no invariant
        unsafe {
            let bytes = b.bytes_mut();
            let value = bytes[index];
            bytes[index] = bytes[len - 1];
            b.truncate_bytes(len - 1);
            value
        }
    }

    pub(crate) fn pop_if<B: Buf<E: Unconstrained>>(
        b: &mut B,
        predicate: impl FnOnce(&mut u8) -> bool,
    ) -> Option<u8> {
        let len = b.bytes().len();
        if len == 0 {
            return None;
        }
        let original = b.bytes()[len - 1];
        let mut candidate = original;
        let take = predicate(&mut candidate);
        if take {
            // The removed byte (with any mutation made by the predicate) is
            // returned; shrinking the view needs no mutable access/copy.
            // SAFETY: no invariant
            unsafe { b.truncate_bytes(len - 1) };
            Some(candidate)
        } else if candidate == original {
            None
        } else {
            // Keep the mutation, copying first only if borrowed or shared.
            // SAFETY: no invariant
            unsafe { b.bytes_mut()[len - 1] = candidate };
            None
        }
    }

    pub(crate) fn retain<B: Buf<E: Unconstrained>>(b: &mut B, mut f: impl FnMut(&u8) -> bool) {
        // first rejected byte, without touching the storage (a borrowed or
        // shared `Hip` stays so when nothing is removed)
        let Some(first) = b.bytes().iter().position(|byte| !f(byte)) else {
            return;
        };
        // `f` already rejected the byte at `first`: compact after it
        compact(b, first + 1, first, |byte| f(byte));
    }

    pub(crate) fn retain_mut<B: Buf<E: Unconstrained>>(
        b: &mut B,
        mut f: impl FnMut(&mut u8) -> bool,
    ) {
        if b.bytes().is_empty() {
            return;
        }
        compact(b, 0, 0, |byte| f(byte));
    }

    pub(crate) fn dedup<B: Buf<E: Unconstrained>>(b: &mut B) {
        // first repeat, without touching the storage
        let Some(first) = b.bytes().windows(2).position(|w| w[0] == w[1]) else {
            return;
        };
        // the byte at `first + 1` repeats the last kept one
        compact_prev(b, first + 2, first + 1, |byte, last| *byte == *last);
    }

    pub(crate) fn dedup_by<B: Buf<E: Unconstrained>>(
        b: &mut B,
        same_bucket: impl FnMut(&mut u8, &mut u8) -> bool,
    ) {
        if b.bytes().len() < 2 {
            return;
        }
        // `compact_prev` calls its predicate as `(current, previous)`, which
        // is the order `Vec::dedup_by` documents: pass it through unchanged
        compact_prev(b, 1, 1, same_bucket);
    }

    /// Compacts the bytes from `read` on: each byte for which `keep(byte)`
    /// returns `true` is moved to `write`. Panic-safe: the unprocessed bytes
    /// are kept.
    fn compact<B: Buf<E: Unconstrained>>(
        b: &mut B,
        read: usize,
        write: usize,
        mut keep: impl FnMut(&mut u8) -> bool,
    ) {
        let len = b.bytes().len();
        debug_assert!(read <= len && write <= read);
        // unique once, before the loop (`keep` cannot reach the value)
        let mut g = Compact {
            buf: b,
            read,
            write,
            len,
        };
        // derived from the guard's reference, after it is built: moving `b`
        // into the guard reborrows it, which would invalidate a pointer into
        // an inline value taken before
        // SAFETY: no invariant
        let base = unsafe { g.buf.bytes_mut() }.as_mut_ptr();
        // Raw pointers instead of `split_at_mut` and indexing: this is the
        // loop `Vec::retain` runs, without a bounds check per byte.
        //
        // SAFETY: `read < len` and `write <= read`, so both reads are in
        // bounds; the only write is at `write`, in bounds because `write <=
        // read < len`. Nothing is written at `read`: a byte dropped from the
        // result is never observed again, and a kept one is written at
        // `write`.
        unsafe {
            while g.read < len {
                let mut byte = base.add(g.read).read();
                let keep = keep(&mut byte);
                g.read += 1;
                if keep {
                    base.add(g.write).write(byte);
                    g.write += 1;
                }
            }
        }
    }

    /// Like [`compact`], the predicate seeing each byte with the last kept
    /// one: `same_bucket(byte, last)`.
    fn compact_prev<B: Buf<E: Unconstrained>>(
        b: &mut B,
        read: usize,
        write: usize,
        mut same_bucket: impl FnMut(&mut u8, &mut u8) -> bool,
    ) {
        let len = b.bytes().len();
        debug_assert!(write >= 1 && write <= read && read <= len);
        let mut g = Compact {
            buf: b,
            read,
            write,
            len,
        };
        // derived from the guard's reference, after it is built: moving `b`
        // into the guard reborrows it, which would invalidate a pointer into
        // an inline value taken before
        // SAFETY: no invariant
        let base = unsafe { g.buf.bytes_mut() }.as_mut_ptr();
        // SAFETY: as in `compact`, and `write >= 1` so `write - 1 < read` is
        // a kept byte: the two `&mut u8` cannot alias, and the single write
        // is at `write`, where a kept byte lands once its turn comes
        unsafe {
            while g.read < len {
                let mut byte = base.add(g.read).read();
                let keep = !same_bucket(&mut byte, &mut *base.add(g.write - 1));
                g.read += 1;
                if keep {
                    base.add(g.write).write(byte);
                    g.write += 1;
                }
            }
        }
    }

    pub(crate) fn resize<B: Buf<E: Unconstrained>>(b: &mut B, new_len: usize, value: u8) {
        // SAFETY: no invariant
        unsafe { b.resize_bytes(new_len, value) };
    }

    pub(crate) fn resize_with<B: Buf<E: Unconstrained>>(
        b: &mut B,
        new_len: usize,
        mut f: impl FnMut() -> u8,
    ) {
        let len = b.bytes().len();
        if new_len <= len {
            // SAFETY: no invariant
            unsafe { b.truncate_bytes(new_len) };
            return;
        }
        b.reserve(new_len - len);
        for _ in len..new_len {
            // SAFETY: no invariant
            unsafe { b.push_byte(f()) };
        }
    }

    #[track_caller]
    pub(crate) fn extend_from_within<B: Buf<E: Unconstrained>>(
        b: &mut B,
        src: impl RangeBounds<usize>,
    ) {
        let len = b.bytes().len();
        let src = range_or_panic(src, len);
        let n = src.len();
        resize(b, len + n, 0);
        // SAFETY: no invariant
        unsafe { b.bytes_mut() }.copy_within(src, len);
    }

    pub(crate) fn make_ascii_lowercase<B: Buf<E: Unconstrained>>(b: &mut B) {
        // a borrowed or shared `Hip` with nothing to change stays so
        if b.bytes().iter().any(u8::is_ascii_uppercase) {
            // SAFETY: no invariant
            unsafe { b.bytes_mut() }.make_ascii_lowercase();
        }
    }

    pub(crate) fn make_ascii_uppercase<B: Buf<E: Unconstrained>>(b: &mut B) {
        if b.bytes().iter().any(u8::is_ascii_lowercase) {
            // SAFETY: no invariant
            unsafe { b.bytes_mut() }.make_ascii_uppercase();
        }
    }
}

/// The `Vec<u8>` operations of the guard (see [`HipMut`]): the value is
/// unique while it lives, so none of them copies the storage first.
impl<'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, E, R> {
    /// Inserts a byte at `index` (see `Vec::insert`).
    ///
    /// # Panics
    ///
    /// If `index > len`.
    #[track_caller]
    #[inline]
    pub fn insert(&mut self, index: usize, element: u8) {
        ops::insert(self, index, element);
    }

    /// Inserts a byte at `index` and returns a reference to it (see
    /// `Vec::insert_mut`).
    ///
    /// # Panics
    ///
    /// If `index > len`.
    #[track_caller]
    #[inline]
    pub fn insert_mut(&mut self, index: usize, element: u8) -> &mut u8 {
        ops::insert_mut(self, index, element)
    }

    /// Appends a byte and returns a reference to it (see `Vec::push_mut`).
    #[inline]
    pub fn push_mut(&mut self, value: u8) -> &mut u8 {
        ops::push_mut(self, value)
    }

    /// Moves all the bytes of `other` to the end of the value, leaving
    /// `other` empty (see `Vec::append`).
    ///
    /// `other` is any byte vector: a `Vec<u8>`, a byte value of any size,
    /// backend or byte encoding, or another guard (see [`ByteVec`]). When the
    /// guard is empty, `other`'s buffer moves over as in [`Hip::append`]
    /// (then made unique: a shared buffer is copied).
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::{HipBytes, SmallBytes};
    /// let mut b = HipBytes::from(b"ab");
    /// let mut v = b"cd".to_vec();
    /// let mut s = SmallBytes::from(b"ef");
    /// let mut m = b.mutate();
    /// m.append(&mut v);
    /// m.append(&mut s);
    /// assert_eq!(m.as_slice(), b"abcdef");
    /// assert!(v.is_empty() && s.is_empty());
    /// ```
    #[inline]
    pub fn append<V: ByteVec + ?Sized>(&mut self, other: &mut V) {
        // bytes that fit inline are copied: cheaper than moving a buffer
        if self.is_empty() && other.appended_bytes().len() > R::INLINE_CAPACITY {
            // the guard makes the buffer unique again (copying a shared one)
            // SAFETY: no invariant
            self.with_hip(|h| *h = unsafe { Hip::from_repr(other.take_repr()) });
        } else {
            self.push_slice(other.appended_bytes());
            other.clear_appended();
        }
    }

    /// Appends bytes (see `Vec::extend_from_slice`).
    #[inline]
    pub fn push_slice(&mut self, addition: &[u8]) {
        self.extend_from_slice(addition);
    }

    /// Removes and returns the byte at `index`, shifting the following ones
    /// (see `Vec::remove`).
    ///
    /// # Panics
    ///
    /// If `index >= len`.
    #[track_caller]
    #[inline]
    pub fn remove(&mut self, index: usize) -> u8 {
        ops::remove(self, index)
    }

    /// Removes and returns the byte at `index`, replaced by the last one
    /// (see `Vec::swap_remove`).
    ///
    /// # Panics
    ///
    /// If `index >= len`.
    #[track_caller]
    #[inline]
    pub fn swap_remove(&mut self, index: usize) -> u8 {
        ops::swap_remove(self, index)
    }

    /// Removes and returns the last byte if `predicate` accepts it (see
    /// `Vec::pop_if`).
    #[inline]
    pub fn pop_if(&mut self, predicate: impl FnOnce(&mut u8) -> bool) -> Option<u8> {
        ops::pop_if(self, predicate)
    }

    /// Keeps the bytes for which `f` returns `true` (see `Vec::retain`).
    #[inline]
    pub fn retain(&mut self, f: impl FnMut(&u8) -> bool) {
        ops::retain(self, f);
    }

    /// Keeps the bytes for which `f` returns `true`, letting it modify them
    /// (see `Vec::retain_mut`).
    #[inline]
    pub fn retain_mut(&mut self, f: impl FnMut(&mut u8) -> bool) {
        ops::retain_mut(self, f);
    }

    /// Removes consecutive repeated bytes (see `Vec::dedup`).
    #[inline]
    pub fn dedup(&mut self) {
        ops::dedup(self);
    }

    /// Removes consecutive bytes with the same key (see `Vec::dedup_by_key`).
    #[inline]
    pub fn dedup_by_key<K: PartialEq>(&mut self, mut key: impl FnMut(&mut u8) -> K) {
        ops::dedup_by(self, |a, b| key(a) == key(b));
    }

    /// Removes consecutive bytes that `same_bucket` puts together (see
    /// `Vec::dedup_by`).
    #[inline]
    pub fn dedup_by(&mut self, same_bucket: impl FnMut(&mut u8, &mut u8) -> bool) {
        ops::dedup_by(self, same_bucket);
    }

    /// Resizes to `new_len` bytes, filling with `value` (see `Vec::resize`).
    #[inline]
    pub fn resize(&mut self, new_len: usize, value: u8) {
        ops::resize(self, new_len, value);
    }

    /// Resizes to `new_len` bytes, filling with the results of `f` (see
    /// `Vec::resize_with`).
    #[inline]
    pub fn resize_with(&mut self, new_len: usize, f: impl FnMut() -> u8) {
        ops::resize_with(self, new_len, f);
    }

    /// Appends a copy of the bytes in `src` (see `Vec::extend_from_within`).
    ///
    /// # Panics
    ///
    /// If `src` is out of bounds.
    #[track_caller]
    #[inline]
    pub fn extend_from_within(&mut self, src: impl RangeBounds<usize>) {
        ops::extend_from_within(self, src);
    }

    /// Splits off the bytes from `at` on, as a new value (see
    /// `Vec::split_off`); this guard keeps its capacity.
    ///
    /// # Panics
    ///
    /// If `at > len`.
    #[track_caller]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    pub fn split_off(&mut self, at: usize) -> Hip<E, R> {
        let len = self.len();
        assert!(
            at <= len,
            "`at` split index (is {at}) should be <= len (is {len})"
        );
        // SAFETY: no invariant
        let tail = unsafe { Hip::from_repr(R::from_slice(&self.as_slice()[at..])) };
        self.truncate(at);
        tail
    }

    /// Lowercases the ASCII letters in place (see
    /// `[u8]::make_ascii_lowercase`).
    #[inline]
    pub const fn make_ascii_lowercase(&mut self) {
        self.as_mut_slice().make_ascii_lowercase();
    }

    /// Uppercases the ASCII letters in place (see
    /// `[u8]::make_ascii_uppercase`).
    #[inline]
    pub const fn make_ascii_uppercase(&mut self) {
        self.as_mut_slice().make_ascii_uppercase();
    }
}

/// The iterator operations of the guard (see [`HipMut`]).
impl<'h, 'a, E: Unconstrained, R: crate::repr::ReprOps<'a>> HipMut<'h, 'a, E, R> {
    /// Removes the bytes in `range`, returning them as an iterator (see
    /// `Vec::drain`).
    ///
    /// The bytes are removed when the iterator is dropped, even if it was
    /// not fully consumed.
    ///
    /// # Panics
    ///
    /// If the range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"abcdef");
    /// let mut m = b.mutate();
    /// let drained: Vec<u8> = m.drain(1..3).collect();
    /// assert_eq!(drained, b"bc");
    /// drop(m);
    /// assert_eq!(b, b"adef");
    /// ```
    #[track_caller]
    pub fn drain(&mut self, range: impl RangeBounds<usize>) -> DrainMut<'_, 'h, 'a, E, R> {
        DrainMut {
            raw: drain(self, range),
            borrow: PhantomData,
        }
    }

    /// Replaces the bytes in `range` by those of `replace_with`, returning
    /// the removed bytes as an iterator (see `Vec::splice`).
    ///
    /// The replacement happens when the iterator is dropped.
    ///
    /// # Panics
    ///
    /// If the range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"abcdef");
    /// let mut m = b.mutate();
    /// let removed: Vec<u8> = m.splice(1..3, *b"XYZ").collect();
    /// assert_eq!(removed, b"bc");
    /// assert_eq!(m.as_slice(), b"aXYZdef");
    /// ```
    #[track_caller]
    pub fn splice<I: IntoIterator<Item = u8>>(
        &mut self,
        range: impl RangeBounds<usize>,
        replace_with: I,
    ) -> SpliceMut<'_, 'h, 'a, E, R, I::IntoIter> {
        SpliceMut {
            raw: splice(self, range, replace_with),
            borrow: PhantomData,
        }
    }

    /// Removes and yields the bytes in `range` for which `filter` returns
    /// `true`, keeping the others in order (see `Vec::extract_if`).
    ///
    /// Bytes not yet visited when the iterator is dropped are kept. If the
    /// iterator is leaked after yielding some items, the value is left
    /// partially compacted with its original length and unspecified contents.
    ///
    /// # Panics
    ///
    /// If the range is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let mut b = HipBytes::from(b"a1b2c3");
    /// let mut m = b.mutate();
    /// let digits: Vec<u8> = m.extract_if(.., |b| b.is_ascii_digit()).collect();
    /// assert_eq!(digits, b"123");
    /// assert_eq!(m.as_slice(), b"abc");
    /// ```
    #[track_caller]
    pub fn extract_if<F: FnMut(&mut u8) -> bool>(
        &mut self,
        range: impl RangeBounds<usize>,
        filter: F,
    ) -> ExtractIfMut<'_, 'h, 'a, E, R, F> {
        ExtractIfMut {
            raw: extract_if(self, range, filter),
            borrow: PhantomData,
        }
    }
}
