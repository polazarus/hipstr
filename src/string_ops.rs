//! The editing part of `String`'s API for the string family
//! ([`HipStr`](crate::HipStr), [`SmallStr`](crate::SmallStr),
//! [`TinyStr`](crate::TinyStr)).
//!
//! Mutating methods copy borrowed or shared values first (copy-on-write);
//! `retain` keeps them as they are when every character is kept.

use alloc::boxed::Box;
use alloc::string::{FromUtf16Error, String};
use alloc::vec::Vec;
use core::fmt;
use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::ops::{Range, RangeBounds};

use crate::buf::RawDrain;
use crate::enc::Str;
use crate::hip::Hip;
use crate::hip_mut::HipMut;

impl<'a, R: crate::repr::ReprOps<'a>> Hip<Str, R> {
    /// Decodes UTF-16 little-endian bytes (see `String::from_utf16le`).
    ///
    /// # Errors
    ///
    /// Returns an error if the bytes are not valid UTF-16 or have an odd length.
    #[inline]
    pub fn from_utf16le(v: &[u8]) -> Result<Self, FromUtf16Error> {
        let (units, odd) = Self::utf16_units(v, true);
        // std builds the error
        Self::decode_utf16(units, v.len() / 2, odd, false)
            .map_or_else(|| String::from_utf16le(v).map(Self::from), Ok)
    }

    /// Decodes UTF-16 little-endian bytes, replacing invalid data with
    /// `U+FFFD` (see `String::from_utf16le_lossy`).
    #[inline]
    #[must_use]
    pub fn from_utf16le_lossy(v: &[u8]) -> Self {
        let (units, odd) = Self::utf16_units(v, true);
        Self::decode_utf16(units, v.len() / 2, odd, true).unwrap_or_default()
    }

    /// Decodes UTF-16 big-endian bytes (see `String::from_utf16be`).
    ///
    /// # Errors
    ///
    /// Returns an error if the bytes are not valid UTF-16 or have an odd length.
    #[inline]
    pub fn from_utf16be(v: &[u8]) -> Result<Self, FromUtf16Error> {
        let (units, odd) = Self::utf16_units(v, false);
        // std builds the error
        Self::decode_utf16(units, v.len() / 2, odd, false)
            .map_or_else(|| String::from_utf16be(v).map(Self::from), Ok)
    }

    /// Decodes UTF-16 big-endian bytes, replacing invalid data with
    /// `U+FFFD` (see `String::from_utf16be_lossy`).
    #[inline]
    #[must_use]
    pub fn from_utf16be_lossy(v: &[u8]) -> Self {
        let (units, odd) = Self::utf16_units(v, false);
        Self::decode_utf16(units, v.len() / 2, odd, true).unwrap_or_default()
    }

    /// Converts a vector of bytes to a string, replacing invalid UTF-8 with
    /// `U+FFFD`, and reusing the buffer when valid (see
    /// `String::from_utf8_lossy_owned`).
    #[inline]
    #[must_use]
    pub fn from_utf8_lossy_owned(v: Vec<u8>) -> Self {
        Self::from(String::from_utf8_lossy_owned(v))
    }

    #[track_caller]
    fn char_range(&self, range: impl RangeBounds<usize>) -> Range<usize> {
        ops::char_range(self.as_inner(), range)
    }

    /// Inserts a character at byte index `idx`.
    ///
    /// # Panics
    ///
    /// Panics if `idx` is out of bounds or not on a char boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("ac");
    /// s.insert(1, 'b');
    /// assert_eq!(s, "abc");
    /// ```
    #[track_caller]
    pub fn insert(&mut self, idx: usize, ch: char) {
        self.insert_str(idx, ch.encode_utf8(&mut [0; 4]));
    }

    /// Inserts a string slice at byte index `idx`.
    ///
    /// # Panics
    ///
    /// Panics if `idx` is out of bounds or not on a char boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("held");
    /// s.insert_str(2, "llo wor");
    /// assert_eq!(s, "hello world");
    /// ```
    #[track_caller]
    pub fn insert_str(&mut self, idx: usize, string: &str) {
        ops::insert_str(self, idx, string);
    }

    /// Removes and returns the character at byte index `idx`.
    ///
    /// # Panics
    ///
    /// Panics if `idx` is not on a char boundary or not before the end.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("été");
    /// assert_eq!(s.remove(0), 'é');
    /// assert_eq!(s, "té");
    /// ```
    #[track_caller]
    pub fn remove(&mut self, idx: usize) -> char {
        ops::remove(self, idx)
    }

    /// Replaces the bytes in `range` by `replace_with`.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds or not on char boundaries.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("α is alpha");
    /// let end = s.find(' ').unwrap();
    /// s.replace_range(..end, "Α");
    /// assert_eq!(s, "Α is alpha");
    /// ```
    #[track_caller]
    pub fn replace_range(&mut self, range: impl RangeBounds<usize>, replace_with: &str) {
        ops::replace_range(self, range, replace_with);
    }

    /// Keeps the characters for which `f` returns `true`, in order.
    ///
    /// Borrowed and shared values are not copied when every character is
    /// kept.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("f_o_ob_ar");
    /// s.retain(|c| c != '_');
    /// assert_eq!(s, "foobar");
    /// ```
    pub fn retain(&mut self, f: impl FnMut(char) -> bool) {
        ops::retain(self, f);
    }

    /// Splits in two at byte index `at`: `self` keeps `[0, at)` and the rest
    /// is returned.
    ///
    /// # Panics
    ///
    /// Panics if `at` is out of bounds or not on a char boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut hello = HipStr::from("Hello, World!");
    /// let world = hello.split_off(7);
    /// assert_eq!(hello, "Hello, ");
    /// assert_eq!(world, "World!");
    /// ```
    #[track_caller]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    pub fn split_off(&mut self, at: usize) -> Self {
        // checks the boundary
        let _ = self.char_range(at..);
        // SAFETY: a suffix from a char boundary is valid UTF-8
        let tail = unsafe { Self::from_repr(self.repr().split_tail(at)) };
        // SAFETY: checked boundary
        unsafe { self.truncate_bytes(at) };
        tail
    }

    /// Appends a copy of the bytes in `src`.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds or not on char boundaries.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("abcde");
    /// s.extend_from_within(2..);
    /// assert_eq!(s, "abcdecde");
    /// ```
    #[track_caller]
    pub fn extend_from_within(&mut self, src: impl RangeBounds<usize>) {
        ops::extend_from_within(self, src);
    }

    /// Removes the characters in the byte `range`, returning them as an
    /// iterator.
    ///
    /// The characters are removed when the iterator is dropped, even if it is
    /// not fully consumed. If it is leaked, the string is left unchanged.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds or not on char boundaries.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("α is alpha, β is beta");
    /// let beta_offset = s.find('β').unwrap();
    /// let t: String = s.drain(..beta_offset).collect();
    /// assert_eq!(t, "α is alpha, ");
    /// assert_eq!(s, "β is beta");
    /// ```
    #[track_caller]
    pub fn drain(&mut self, range: impl RangeBounds<usize>) -> Drain<'_, 'a, R> {
        let range = self.char_range(range);
        Drain {
            // SAFETY: in bounds, on char boundaries
            raw: unsafe { RawDrain::new(self, range) },
            borrow: PhantomData,
        }
    }

    /// Converts into a boxed string slice.
    #[must_use]
    pub fn into_boxed_str(self) -> Box<str> {
        self.into_string().into_boxed_str()
    }

    /// Leaks the string, returning a mutable reference to it (see
    /// `String::leak`).
    #[must_use]
    pub fn leak<'b>(self) -> &'b mut str {
        self.into_string().leak()
    }
}

/// Public draining iterators over the core.
macro_rules! str_drain {
    (owner: $owner:literal, lifetimes: [$($lt:lifetime),*], buf: $buf:ty, drain: $drain:ident $(,)?) => {
        #[doc = concat!("Draining iterator returned by [`", $owner, "::drain`] on strings.")]
        #[doc = ""]
        #[doc = "Yields `char`s from the front or from the back, and removes the range from"]
        #[doc = "the value when dropped, even if it was not fully consumed; leaking it"]
        #[doc = "leaves the value unchanged. [`as_str`](Self::as_str) is the characters not"]
        #[doc = "yet yielded."]
        pub struct $drain<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> {
            raw: RawDrain<'g, $buf>,
            borrow: PhantomData<&'a ()>,
        }

        impl<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> $drain<$($lt,)* 'a, R> {
            /// The characters not yet yielded.
            #[must_use]
            pub fn as_str(&self) -> &str {
                // SAFETY: the range is on char boundaries (checked on
                // creation), and so is every step
                unsafe { core::str::from_utf8_unchecked(self.raw.as_slice()) }
            }
        }

        impl<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> AsRef<str> for $drain<$($lt,)* 'a, R> {
            fn as_ref(&self) -> &str {
                self.as_str()
            }
        }

        impl<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> AsRef<[u8]> for $drain<$($lt,)* 'a, R> {
            fn as_ref(&self) -> &[u8] {
                self.as_str().as_bytes()
            }
        }

        impl<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> fmt::Debug for $drain<$($lt,)* 'a, R> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_tuple("Drain").field(&self.as_str()).finish()
            }
        }

        impl<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> Iterator for $drain<$($lt,)* 'a, R> {
            type Item = char;

            #[inline]
            fn next(&mut self) -> Option<char> {
                let ch = self.as_str().chars().next()?;
                self.raw.advance(ch.len_utf8());
                Some(ch)
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.as_str().chars().size_hint()
            }

            #[inline]
            fn last(mut self) -> Option<char> {
                self.next_back()
            }
        }

        impl<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> DoubleEndedIterator for $drain<$($lt,)* 'a, R> {
            #[inline]
            fn next_back(&mut self) -> Option<char> {
                let ch = self.as_str().chars().next_back()?;
                self.raw.advance_back(ch.len_utf8());
                Some(ch)
            }
        }

        impl<$($lt,)* 'a, R: crate::repr::ReprOps<'a>> FusedIterator for $drain<$($lt,)* 'a, R> {}
    };
}

str_drain! { owner: "Hip", lifetimes: ['g], buf: Hip<Str, R>, drain: Drain }
str_drain! { owner: "HipMut", lifetimes: ['g, 'h], buf: HipMut<'h, 'a, Str, R>, drain: DrainMut }

/// The string operations, once for [`Hip`] and [`HipMut`] (see
/// [`Buf`](crate::buf::Buf)).
pub(crate) mod ops {
    use core::ops::{Range, RangeBounds};

    use crate::buf::Buf;
    use crate::enc::Str;
    use crate::slice::range_or_panic;

    #[track_caller]
    fn assert_boundary(s: &str, index: usize, what: &str) {
        assert!(
            s.is_char_boundary(index),
            "{what} index {index} is not a char boundary"
        );
    }

    /// The byte range, checked to be in bounds and on char boundaries.
    #[track_caller]
    pub(crate) fn char_range(s: &str, range: impl RangeBounds<usize>) -> Range<usize> {
        let range = range_or_panic(range, s.len());
        assert_boundary(s, range.start, "start");
        assert_boundary(s, range.end, "end");
        range
    }

    /// # Safety
    ///
    /// `range` must lie on char boundaries.
    #[inline]
    unsafe fn replace_bytes<B: Buf<E = Str>>(b: &mut B, range: Range<usize>, with: &str) {
        // SAFETY: cut at char boundaries, filled with UTF-8 (precondition)
        unsafe { b.splice_bytes(range, with.as_bytes()) }
    }

    #[track_caller]
    pub(crate) fn insert_str<B: Buf<E = Str>>(b: &mut B, idx: usize, string: &str) {
        let range = char_range(b.inner(), idx..idx);
        // SAFETY: checked boundary
        unsafe { replace_bytes(b, range, string) };
    }

    #[track_caller]
    pub(crate) fn remove<B: Buf<E = Str>>(b: &mut B, idx: usize) -> char {
        let Some(ch) = b.inner()[idx..].chars().next() else {
            panic!("cannot remove a char from the end of a string");
        };
        // SAFETY: a whole character
        unsafe { replace_bytes(b, idx..idx + ch.len_utf8(), "") };
        ch
    }

    #[track_caller]
    pub(crate) fn replace_range<B: Buf<E = Str>>(
        b: &mut B,
        range: impl RangeBounds<usize>,
        replace_with: &str,
    ) {
        let range = char_range(b.inner(), range);
        // SAFETY: checked boundaries
        unsafe { replace_bytes(b, range, replace_with) };
    }

    pub(crate) fn retain<B: Buf<E = Str>>(b: &mut B, mut f: impl FnMut(char) -> bool) {
        struct Guard<'g, B: Buf<E = Str>> {
            buf: &'g mut B,
            read: usize,
            write: usize,
            len: usize,
        }
        impl<B: Buf<E = Str>> Drop for Guard<'_, B> {
            fn drop(&mut self) {
                // SAFETY: `[0, write)` holds whole kept characters and
                // `[read, len)` the unvisited ones: moving them together
                // restores valid UTF-8
                unsafe {
                    let bytes = self.buf.bytes_mut();
                    bytes.copy_within(self.read..self.len, self.write);
                    self.buf.truncate_bytes(self.len - (self.read - self.write));
                }
            }
        }

        // first rejected character, without touching the storage (a borrowed
        // or shared `Hip` stays so when every character is kept)
        let Some((first, ch)) = b.inner().char_indices().find(|&(_, c)| !f(c)) else {
            return;
        };
        let len = b.bytes().len();
        let mut g = Guard {
            buf: b,
            read: first + ch.len_utf8(),
            write: first,
            len,
        };
        // unique once, before the loop (`f` cannot reach the value); derived
        // from the guard's reference, after it is built (moving `b` into the
        // guard reborrows it, invalidating a pointer into an inline value)
        // SAFETY: the guard restores the invariant, even on panic
        let base = unsafe { g.buf.bytes_mut() }.as_mut_ptr();
        // SAFETY: `len` bytes at `base`, unique; `write <= read <= len`
        let bytes = unsafe { core::slice::from_raw_parts_mut(base, len) };
        while g.read < len {
            // ASCII is the common case: the byte is the character, no `Chars`
            // iterator to build and no UTF-8 decoding
            let byte = bytes[g.read];
            let (ch, n) = if byte < 0x80 {
                (char::from(byte), 1)
            } else {
                // SAFETY: `read` is at a char boundary of the original string
                let rest = unsafe { core::str::from_utf8_unchecked(&bytes[g.read..]) };
                // a non-empty string starting on a char boundary has a
                // first character
                let ch = rest.chars().next().unwrap_or_default();
                (ch, ch.len_utf8())
            };
            let keep = f(ch);
            if keep {
                bytes.copy_within(g.read..g.read + n, g.write);
                g.write += n;
            }
            g.read += n;
        }
    }

    #[track_caller]
    pub(crate) fn extend_from_within<B: Buf<E = Str>>(b: &mut B, src: impl RangeBounds<usize>) {
        let src = char_range(b.inner(), src);
        let len = b.bytes().len();
        // SAFETY: the zeroes (valid UTF-8) are overwritten by whole characters
        unsafe {
            b.resize_bytes(len + src.len(), 0);
            b.bytes_mut().copy_within(src, len);
        }
    }
}

/// The `String` operations of the guard (see [`HipMut`]): the value is
/// unique while it lives, so none of them copies the storage first.
impl<'a, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, Str, R> {
    /// Inserts a character at byte index `idx` (see `String::insert`).
    ///
    /// # Panics
    ///
    /// If `idx` is out of bounds or not on a char boundary.
    #[track_caller]
    #[inline]
    pub fn insert(&mut self, idx: usize, ch: char) {
        ops::insert_str(self, idx, ch.encode_utf8(&mut [0; 4]));
    }

    /// Inserts a string at byte index `idx` (see `String::insert_str`).
    ///
    /// # Panics
    ///
    /// If `idx` is out of bounds or not on a char boundary.
    #[track_caller]
    #[inline]
    pub fn insert_str(&mut self, idx: usize, string: &str) {
        ops::insert_str(self, idx, string);
    }

    /// Removes and returns the character at byte index `idx` (see
    /// `String::remove`).
    ///
    /// # Panics
    ///
    /// If `idx` is not on a char boundary, or is the end of the string.
    #[track_caller]
    #[inline]
    pub fn remove(&mut self, idx: usize) -> char {
        ops::remove(self, idx)
    }

    /// Replaces the bytes in `range` by `replace_with` (see
    /// `String::replace_range`).
    ///
    /// # Panics
    ///
    /// If `range` is out of bounds or not on char boundaries.
    #[track_caller]
    #[inline]
    pub fn replace_range(&mut self, range: impl RangeBounds<usize>, replace_with: &str) {
        ops::replace_range(self, range, replace_with);
    }

    /// Keeps the characters for which `f` returns `true` (see
    /// `String::retain`).
    #[inline]
    pub fn retain(&mut self, f: impl FnMut(char) -> bool) {
        ops::retain(self, f);
    }

    /// Appends a copy of the bytes in `src` (see
    /// `String::extend_from_within`).
    ///
    /// # Panics
    ///
    /// If `src` is out of bounds or not on char boundaries.
    #[track_caller]
    #[inline]
    pub fn extend_from_within(&mut self, src: impl RangeBounds<usize>) {
        ops::extend_from_within(self, src);
    }

    /// Splits off the string from byte index `at` on, as a new value (see
    /// `String::split_off`); this guard keeps its capacity.
    ///
    /// # Panics
    ///
    /// If `at` is out of bounds or not on a char boundary.
    #[track_caller]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    pub fn split_off(&mut self, at: usize) -> Hip<Str, R> {
        let _ = ops::char_range(self.as_str(), at..);
        let tail = Hip::from_inner(&self.as_str()[at..]);
        self.truncate(at);
        tail
    }

    /// Lowercases the ASCII letters in place (see
    /// `str::make_ascii_lowercase`).
    #[inline]
    pub const fn make_ascii_lowercase(&mut self) {
        self.as_mut_str().make_ascii_lowercase();
    }

    /// Uppercases the ASCII letters in place (see
    /// `str::make_ascii_uppercase`).
    #[inline]
    pub const fn make_ascii_uppercase(&mut self) {
        self.as_mut_str().make_ascii_uppercase();
    }
}

/// The draining operation of the guard (see [`HipMut`]).
impl<'h, 'a, R: crate::repr::ReprOps<'a>> HipMut<'h, 'a, Str, R> {
    /// Removes the characters in the byte `range`, returning them as an
    /// iterator (see `String::drain`).
    ///
    /// The characters are removed when the iterator is dropped, even if it
    /// was not fully consumed.
    ///
    /// # Panics
    ///
    /// If the range is out of bounds or not on char boundaries.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("α is alpha, β is beta");
    /// let mut m = s.mutate();
    /// let beta_offset = m.find('β').unwrap();
    /// let t: String = m.drain(..beta_offset).collect();
    /// assert_eq!(t, "α is alpha, ");
    /// assert_eq!(m.as_str(), "β is beta");
    /// ```
    #[track_caller]
    pub fn drain(&mut self, range: impl RangeBounds<usize>) -> DrainMut<'_, 'h, 'a, R> {
        let range = ops::char_range(self, range);
        DrainMut {
            // SAFETY: in bounds, on char boundaries
            raw: unsafe { RawDrain::new(self, range) },
            borrow: PhantomData,
        }
    }
}

/// Values the library builds itself are written in place, through the guard:
/// no `String` in between to adopt (with its boxed header and spare
/// capacity) or to copy (Small and Tiny never adopt).
impl<'a, R: crate::repr::ReprOps<'a>> Hip<Str, R> {
    /// Builds a value through the guard, with room for `capacity` bytes
    /// (moved inline at the end if short).
    pub(crate) fn build<T>(
        capacity: usize,
        f: impl FnOnce(&mut HipMut<'_, 'a, Str, R>) -> T,
    ) -> (Self, T) {
        // SAFETY: the empty value is valid
        let mut out = unsafe { Self::from_repr(R::new()) };
        let result = {
            let mut m = out.mutate();
            m.reserve(capacity);
            f(&mut m)
        };
        (out, result)
    }

    /// Decodes UTF-16 units, replacing unpaired surrogates (and a dangling
    /// byte, `odd`) by U+FFFD if `lossy`; `None` at the first one otherwise.
    pub(crate) fn decode_utf16(
        units: impl Iterator<Item = u16>,
        capacity: usize,
        odd: bool,
        lossy: bool,
    ) -> Option<Self> {
        if odd && !lossy {
            return None;
        }
        let (out, ok) = Self::build(capacity, |m| {
            for ch in char::decode_utf16(units) {
                match ch {
                    Ok(ch) => m.push(ch),
                    Err(_) if lossy => m.push(char::REPLACEMENT_CHARACTER),
                    Err(_) => return false,
                }
            }
            if odd {
                m.push(char::REPLACEMENT_CHARACTER);
            }
            true
        });
        ok.then_some(out)
    }

    /// The UTF-16 units of `v` (two bytes each, `le` or big-endian), and
    /// whether a byte is left over.
    pub(crate) fn utf16_units(v: &[u8], le: bool) -> (impl Iterator<Item = u16> + '_, bool) {
        let units = v.as_chunks::<2>().0.iter().map(move |&pair| {
            if le {
                u16::from_le_bytes(pair)
            } else {
                u16::from_be_bytes(pair)
            }
        });
        (units, v.len() % 2 == 1)
    }
}
