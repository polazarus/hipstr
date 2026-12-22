//! Slicing for the 3-word (`Hip*`) types: a slice is a value of its own that
//! keeps its parent's buffer alive, so it outlives the parent.
//!
//! There are two ways in:
//!
//! - a range: `slice`, `try_slice` and `slice_unchecked`, for
//!   [`HipBytes`] and [`HipStr`] only (UTF-8
//!   must be cut at char boundaries, bytes have no such rule);
//! - a subslice of the value: [`slice_ref`],
//!   [`try_slice_ref`] and
//!   [`slice_ref_unchecked`], for every family, C
//!   strings, OS strings, paths and `bstr` byte strings included.
//!
//! `slice` and `slice_ref` panic on an invalid request; `try_slice` returns a
//! [`SliceError`], which reports the requested range, the kind of failure
//! (`kind`) and the value itself (`source`), while `try_slice_ref` returns
//! `None`; the `_unchecked` functions are `unsafe`, trusting the caller for the
//! range or the containment instead of checking it.
//!
//! Slicing is not always free: a slice of a heap value that fits inline is
//! copied into the slice's own inline storage, and the `Unique` backend copies
//! the bytes instead of sharing them, as its clones do. Only the 3-word types
//! have these methods; the 2-word and 1-word types do not slice (see the
//! [three sizes](crate#three-sizes) table). The slicing methods need the `hip`
//! feature; without it, only the error types are here.
//!
//! # Examples
//!
//! A slice outlives the value it came from:
//!
//! ```
//! use hipstr::HipStr;
//!
//! let sentence = HipStr::from("a sentence long enough to live on the heap");
//! assert!(sentence.slice(0..1).is_inline()); // short slices are copied inline
//!
//! let rest = sentence.slice(2..); // long enough to share the buffer
//! assert_eq!(rest.as_ptr(), sentence[2..].as_ptr());
//! drop(sentence);
//! assert_eq!(rest, "sentence long enough to live on the heap");
//! ```
//!
//! A range, a subslice of the value, and their checked and unchecked variants:
//!
//! ```
//! use hipstr::HipStr;
//! use hipstr::slice::SliceErrorKind;
//!
//! let s = HipStr::from("Rust \u{1F980}");
//!
//! assert_eq!(s.slice(5..), "\u{1F980}");
//! assert_eq!(s.slice_ref(&s[5..]), "\u{1F980}");
//!
//! assert_eq!(s.try_slice(0..4), Ok(HipStr::from("Rust")));
//! assert_eq!(
//!     s.try_slice(5..6).unwrap_err().kind(),
//!     SliceErrorKind::EndNotACharBoundary
//! );
//! assert!(s.try_slice_ref("z").is_none());
//!
//! // SAFETY: `&s[5..]` points inside `s`, and 5 is a char boundary
//! assert_eq!(unsafe { s.slice_ref_unchecked(&s[5..]) }, "\u{1F980}");
//! ```
//!
#![doc = hip_bytes!()]
#![doc = hip_str!()]
#![doc = slice_ref!()]
#![doc = try_slice_ref!()]
#![doc = slice_ref_unchecked!()]

use core::fmt;
use core::ops::{Bound, Range, RangeBounds};

#[cfg(feature = "hip")]
use super::backend::Backend;
#[cfg(feature = "bytes")]
use super::enc::Bytes;
use super::enc::Encoding;
#[cfg(feature = "str")]
use super::enc::Str;
use super::hip::Hip;
#[cfg(feature = "hip")]
use super::repr::Wide;

/// Kind of slicing error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SliceErrorKind {
    /// Start index should be less than or equal to the end index.
    StartGreaterThanEnd,
    /// Start index out of bounds.
    StartOutOfBounds,
    /// End index out of bounds.
    EndOutOfBounds,
    /// Start index is not at a char boundary.
    StartNotACharBoundary,
    /// End index is not at a char boundary.
    EndNotACharBoundary,
}

impl fmt::Display for SliceErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::StartGreaterThanEnd => "start index is greater than end index",
            Self::StartOutOfBounds => "start index out of bounds",
            Self::EndOutOfBounds => "end index out of bounds",
            Self::StartNotACharBoundary => "start index is not at a char boundary",
            Self::EndNotACharBoundary => "end index is not at a char boundary",
        })
    }
}

/// Slicing error, borrowing the value that failed to slice.
///
/// # Examples
///
/// ```
/// use hipstr::HipStr;
/// use hipstr::slice::SliceErrorKind;
///
/// let s = HipStr::from("Rust \u{1F980}");
/// let err = s.try_slice(5..6).unwrap_err();
/// assert_eq!(err.kind(), SliceErrorKind::EndNotACharBoundary);
/// assert_eq!(err.range(), 5..6);
/// assert_eq!(err.as_source(), &s); // the value comes back, unsliced
/// ```
pub struct SliceError<'s, E: Encoding, R> {
    kind: SliceErrorKind,
    range: Range<usize>,
    source: &'s Hip<E, R>,
}

impl<E: Encoding, R> Clone for SliceError<'_, E, R> {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind,
            range: self.range.clone(),
            source: self.source,
        }
    }
}

impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> Eq for SliceError<'_, E, R> where E::Slice: Eq {}

impl<'a, E: Encoding, R: crate::repr::ReprOps<'a>> PartialEq for SliceError<'_, E, R>
where
    E::Slice: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.range == other.range && self.source == other.source
    }
}

impl<'s, E: Encoding, R> SliceError<'s, E, R> {
    /// What is wrong with the range.
    #[inline]
    #[must_use]
    pub const fn kind(&self) -> SliceErrorKind {
        self.kind
    }

    /// The start of the requested range.
    #[inline]
    #[must_use]
    pub const fn start(&self) -> usize {
        self.range.start
    }

    /// The end of the requested range.
    #[inline]
    #[must_use]
    pub const fn end(&self) -> usize {
        self.range.end
    }

    /// The requested range.
    #[inline]
    #[must_use]
    pub fn range(&self) -> Range<usize> {
        self.range.clone()
    }

    /// The value that failed to slice.
    #[inline]
    #[must_use]
    pub const fn as_source(&self) -> &'s Hip<E, R> {
        self.source
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Debug for SliceError<'_, Str, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SliceError")
            .field("kind", &self.kind)
            .field("start", &self.range.start)
            .field("end", &self.range.end)
            .field("string", &self.source.as_inner())
            .finish()
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Display for SliceError<'_, Str, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (start, end, string) = (self.range.start, self.range.end, self.source.as_inner());
        match self.kind {
            SliceErrorKind::StartGreaterThanEnd => write!(
                f,
                "range starts at {start} but ends at {end} when slicing `{string}`"
            ),
            SliceErrorKind::StartOutOfBounds => {
                write!(
                    f,
                    "range start index {start} is out of bounds of `{string}`"
                )
            }
            SliceErrorKind::EndOutOfBounds => {
                write!(f, "range end index {end} is out of bounds of `{string}`")
            }
            SliceErrorKind::StartNotACharBoundary => {
                write!(
                    f,
                    "range start index {start} is not a char boundary of `{string}`"
                )
            }
            SliceErrorKind::EndNotACharBoundary => {
                write!(
                    f,
                    "range end index {end} is not a char boundary of `{string}`"
                )
            }
        }
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Debug for SliceError<'_, Bytes, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SliceError")
            .field("kind", &self.kind)
            .field("start", &self.range.start)
            .field("end", &self.range.end)
            .field("bytes", &self.source.as_inner())
            .finish()
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Display for SliceError<'_, Bytes, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (start, end, len) = (
            self.range.start,
            self.range.end,
            self.source.as_inner().len(),
        );
        match self.kind {
            SliceErrorKind::StartGreaterThanEnd => {
                write!(f, "range starts at {start} but ends at {end}")
            }
            SliceErrorKind::StartOutOfBounds => {
                write!(
                    f,
                    "range start index {start} out of bounds for slice of length {len}"
                )
            }
            SliceErrorKind::EndOutOfBounds => {
                write!(
                    f,
                    "range end index {end} out of bounds for slice of length {len}"
                )
            }
            // not produced for bytes
            SliceErrorKind::StartNotACharBoundary | SliceErrorKind::EndNotACharBoundary => {
                fmt::Display::fmt(&self.kind, f)
            }
        }
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> core::error::Error for SliceError<'_, Str, R> {}
#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> core::error::Error for SliceError<'_, Bytes, R> {}

/// Resolves `range` against `len`.
pub(crate) fn simplify(
    range: impl RangeBounds<usize>,
    len: usize,
) -> Result<Range<usize>, (SliceErrorKind, Range<usize>)> {
    let start = match range.start_bound() {
        Bound::Included(&s) => s,
        Bound::Excluded(&s) => s.saturating_add(1),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&e) => e.saturating_add(1),
        Bound::Excluded(&e) => e,
        Bound::Unbounded => len,
    };
    let kind = if start > len {
        SliceErrorKind::StartOutOfBounds
    } else if end > len {
        SliceErrorKind::EndOutOfBounds
    } else if start > end {
        SliceErrorKind::StartGreaterThanEnd
    } else {
        return Ok(start..end);
    };
    Err((kind, start..end))
}

/// Resolves `range` against `len`, panicking like slice indexing.
#[track_caller]
pub(crate) fn range_or_panic(range: impl RangeBounds<usize>, len: usize) -> Range<usize> {
    match simplify(range, len) {
        Ok(range) => range,
        Err((SliceErrorKind::StartOutOfBounds, r)) => {
            panic!(
                "range start index {} out of range for slice of length {len}",
                r.start
            )
        }
        Err((SliceErrorKind::EndOutOfBounds, r)) => {
            panic!(
                "range end index {} out of range for slice of length {len}",
                r.end
            )
        }
        Err((_, r)) => panic!("slice index starts at {} but ends at {}", r.start, r.end),
    }
}

#[cfg(feature = "hip")]
impl<E: Encoding, B: Backend> Hip<E, Wide<'_, B>> {
    /// # Safety
    ///
    /// `range` must be in bounds and cut at valid boundaries for `E`.
    #[inline]
    unsafe fn slice_bytes(&self, range: Range<usize>) -> Self {
        // SAFETY: precondition
        unsafe { Self::from_repr(self.repr().slice(range)) }
    }

    /// Extracts a subslice as its own value of the same family: `HipStr` from a
    /// `&str`, `HipBytes` from a `&[u8]`, `HipOsStr` from an `&OsStr`, and so
    /// on. For the families without range slicing (C strings, OS strings,
    /// paths, `bstr` byte strings), this is the only way to slice.
    ///
    /// # Panics
    ///
    /// Panics if `sub` is not part of `self`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let a = HipStr::from("abc");
    /// let sl = &a[0..2];
    /// assert_eq!(a.slice_ref(sl), HipStr::from("ab"));
    /// ```
    #[must_use]
    pub fn slice_ref(&self, sub: &E::Slice) -> Self {
        self.try_slice_ref(sub)
            .expect("slice reference not inside the value")
    }

    /// Returns a subslice as its own value of the same family, if `sub` points
    /// inside `self` (see [`slice_ref`](Self::slice_ref)).
    ///
    /// Returns `None` if `sub` is not a part of `self`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let a = HipStr::from("abc");
    /// let sl = &a[0..2];
    /// assert_eq!(a.try_slice_ref(sl), Some(HipStr::from("ab")));
    /// assert!(a.try_slice_ref("z").is_none());
    /// ```
    #[must_use]
    pub fn try_slice_ref(&self, sub: &E::Slice) -> Option<Self> {
        // the standard library answers the containment question; its range is
        // the `ops::Range` the slicing below takes
        let range = self.bytes().subslice_range(E::as_bytes(sub))?;
        // SAFETY: in bounds, and `sub` is a valid `E::Slice` so its bounds are
        // valid cut points
        Some(unsafe { self.slice_bytes(range.into()) })
    }

    /// Like [`slice_ref`](Self::slice_ref) without checking that `sub`
    /// points inside `self`.
    ///
    /// # Safety
    ///
    /// `sub` must point inside `self`.
    #[must_use]
    pub unsafe fn slice_ref_unchecked(&self, sub: &E::Slice) -> Self {
        let outer = self.bytes().as_ptr();
        let inner = E::as_bytes(sub);
        // SAFETY: `inner` points inside `self` (precondition)
        let start = unsafe { inner.as_ptr().byte_offset_from_unsigned(outer) };
        // SAFETY: precondition
        unsafe { self.slice_bytes(start..start + inner.len()) }
    }
}

#[cfg(all(feature = "hip", feature = "bytes"))]
impl<'a, B: Backend> Hip<Bytes, Wide<'a, B>> {
    /// Extracts a slice as its own `HipBytes`.
    ///
    /// # Panics
    ///
    /// Panics if the range is out of bounds or if its start is greater than its
    /// end; any in-bounds range is a valid cut for bytes.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let a = HipBytes::from(b"abc");
    /// assert_eq!(a.slice(0..2), HipBytes::from(b"ab"));
    /// ```
    #[must_use]
    pub fn slice(&self, range: impl RangeBounds<usize>) -> Self {
        match self.try_slice(range) {
            Ok(s) => s,
            Err(e) => panic!("{e}"),
        }
    }

    /// Returns a `HipBytes` of a range of bytes in this `HipBytes`, if the range is
    /// valid.
    ///
    /// # Errors
    ///
    /// This function will return an error if the range is invalid.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipBytes;
    /// let a = HipBytes::from(b"abc");
    /// assert_eq!(a.try_slice(0..2), Ok(HipBytes::from(b"ab")));
    /// assert!(a.try_slice(0..4).is_err());
    /// ```
    pub fn try_slice(
        &self,
        range: impl RangeBounds<usize>,
    ) -> Result<Self, SliceError<'_, Bytes, Wide<'a, B>>> {
        let range = simplify(range, self.len()).map_err(|(kind, range)| SliceError {
            kind,
            range,
            source: self,
        })?;
        // SAFETY: in bounds, any cut is valid for bytes
        Ok(unsafe { self.slice_bytes(range) })
    }

    /// Returns a subslice without bound checks.
    ///
    /// # Safety
    ///
    /// The range must be in bounds, with its start at most its end.
    #[must_use]
    pub unsafe fn slice_unchecked(&self, range: impl RangeBounds<usize>) -> Self {
        let range = simplify(range, self.len()).unwrap_or_else(|(_, r)| r);
        debug_assert!(
            range.start <= range.end && range.end <= self.len(),
            "range out of bounds"
        );
        // SAFETY: precondition
        unsafe { self.slice_bytes(range) }
    }
}

#[cfg(all(feature = "hip", feature = "str"))]
impl<'a, B: Backend> Hip<Str, Wide<'a, B>> {
    /// Extracts a slice as its own `HipStr`.
    ///
    /// # Panics
    ///
    /// Panics if the range is invalid: out of bounds or not at char boundaries.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let a = HipStr::from("abc");
    /// assert_eq!(a.slice(0..2), HipStr::from("ab"));
    /// ```
    #[must_use]
    pub fn slice(&self, range: impl RangeBounds<usize>) -> Self {
        match self.try_slice(range) {
            Ok(s) => s,
            Err(e) => panic!("{e}"),
        }
    }

    /// Returns a `HipStr` of a range of bytes in this `HipStr`, if the range is
    /// valid and at char boundaries.
    ///
    /// # Errors
    ///
    /// This function will return an error if the range is invalid or if the
    /// range is not at char boundaries.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let a = HipStr::from("Rust \u{1F980}");
    /// assert_eq!(a.try_slice(0..4), Ok(HipStr::from("Rust")));
    /// assert!(a.try_slice(5..6).is_err());
    /// ```
    pub fn try_slice(
        &self,
        range: impl RangeBounds<usize>,
    ) -> Result<Self, SliceError<'_, Str, Wide<'a, B>>> {
        let error = |kind, range| SliceError {
            kind,
            range,
            source: self,
        };
        let range = simplify(range, self.len()).map_err(|(kind, range)| error(kind, range))?;
        if !self.as_str().is_char_boundary(range.start) {
            return Err(error(SliceErrorKind::StartNotACharBoundary, range));
        }
        if !self.as_str().is_char_boundary(range.end) {
            return Err(error(SliceErrorKind::EndNotACharBoundary, range));
        }
        // SAFETY: in bounds, at char boundaries
        Ok(unsafe { self.slice_bytes(range) })
    }

    /// Returns a substring without bound or boundary checks.
    ///
    /// # Safety
    ///
    /// The range must be in bounds, with its start at most its end, and at
    /// char boundaries.
    #[must_use]
    pub unsafe fn slice_unchecked(&self, range: impl RangeBounds<usize>) -> Self {
        let range = simplify(range, self.len()).unwrap_or_else(|(_, r)| r);
        debug_assert!(
            range.start <= range.end && range.end <= self.len(),
            "range out of bounds"
        );
        debug_assert!(
            self.as_str().is_char_boundary(range.start)
                && self.as_str().is_char_boundary(range.end),
            "range not at char boundaries"
        );
        // SAFETY: precondition
        unsafe { self.slice_bytes(range) }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use alloc::string::ToString;

    use super::*;

    #[test]
    fn bytes_error_with_char_kind() {
        // not produced for bytes, displayed anyway
        let source = crate::HipBytes::from(&b"abc"[..]);
        let e = SliceError {
            kind: SliceErrorKind::StartNotACharBoundary,
            range: 1..2,
            source: &source,
        };
        assert_eq!(
            e.to_string(),
            SliceErrorKind::StartNotACharBoundary.to_string()
        );
    }

    #[test]
    #[should_panic(expected = "range start index 5 out of range for slice of length 3")]
    fn start_out_of_range() {
        let _ = range_or_panic(5.., 3);
    }
}
