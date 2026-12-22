//! Patterns for the splitting, matching and trimming methods of
//! `HipStr`, which return shared slices (`HipStr`s) rather
//! than `&str`s.
//!
//! [`Pattern`] mirrors the patterns of `str`'s methods: it is implemented for
//! `char`, `&str`, `&&str`, `&String`, `&[char]`, `&[char; N]`, `[char; N]`
//! and `FnMut(char) -> bool` closures, each delegating to the matching `str`
//! method.
//!
//! The methods that only report a position or a `&str` (`find`, `contains`,
//! `split_at`, …) are `str`'s, reached through `Deref`; the pattern traits
//! below are for the methods that return `HipStr`s.
//!
//! # Examples
//!
//! ```
//! use hipstr::HipStr;
//!
//! // a `char` separates, and the pieces are slices of the source
//! let csv = HipStr::from("a,b,c");
//! let fields: Vec<HipStr> = csv.split(',').collect();
//! assert_eq!(fields, ["a", "b", "c"]);
//!
//! // a closure matches
//! let spaced = HipStr::from("one  two");
//! assert_eq!(spaced.matches(|c: char| c.is_whitespace()).count(), 2);
//!
//! // the traits are tiered: `strip_suffix` takes a `ReversePattern` (a `&str`
//! // is one), `trim_matches` takes a `DoubleEndedPattern` (a `char` is one, a
//! // `&str` is not)
//! let flag = HipStr::from("data--");
//! assert_eq!(flag.strip_suffix("--"), Some("data".into()));
//! assert_eq!(flag.trim_matches('-'), "data");
//! ```
//!
//! The traits are sealed: the pieces a pattern returns are adopted as
//! slices of the haystack without checks, which only the crate's patterns
//! (delegating to `str`'s methods) can guarantee.
//!
//! ```compile_fail,E0277
//! struct Mine;
//! impl hipstr::pattern::Pattern for Mine {
//!     // …
//! #   type Split<'a> = core::iter::Empty<&'a str>;
//! #   fn split(self, _: &str) -> Self::Split<'_> { core::iter::empty() }
//! #   type SplitInclusive<'a> = core::iter::Empty<&'a str>;
//! #   fn split_inclusive(self, _: &str) -> Self::SplitInclusive<'_> { core::iter::empty() }
//! #   type SplitTerminator<'a> = core::iter::Empty<&'a str>;
//! #   fn split_terminator(self, _: &str) -> Self::SplitTerminator<'_> { core::iter::empty() }
//! #   type SplitN<'a> = core::iter::Empty<&'a str>;
//! #   fn splitn(self, _: usize, _: &str) -> Self::SplitN<'_> { core::iter::empty() }
//! #   fn split_once(self, _: &str) -> Option<(&str, &str)> { None }
//! #   type Matches<'a> = core::iter::Empty<&'a str>;
//! #   fn matches(self, _: &str) -> Self::Matches<'_> { core::iter::empty() }
//! #   type MatchIndices<'a> = core::iter::Empty<(usize, &'a str)>;
//! #   fn match_indices(self, _: &str) -> Self::MatchIndices<'_> { core::iter::empty() }
//! #   fn trim_start_matches(self, s: &str) -> &str { s }
//! #   fn strip_prefix(self, _: &str) -> Option<&str> { None }
//! }
//! ```

#![allow(clippy::module_name_repetitions)]

use alloc::string::String;

#[cfg(feature = "hip")]
use super::backend::Backend;
#[cfg(feature = "hip")]
use super::str::HipStr;

#[cfg(feature = "hip")]
/// Turns a piece returned by a pattern (a `&str`, or an index and a `&str`)
/// into a slice of the source `HipStr` (internal to the pattern iterators).
#[cfg(feature = "hip")]
#[doc(hidden)]
pub trait Adopt<'borrow, B>: sealed::Adopt
where
    B: Backend,
{
    /// The adopted piece.
    type Output;

    /// Adopts the piece as a slice of `source`.
    ///
    /// # Safety
    ///
    /// The piece must be part of `source`.
    unsafe fn adopt_unchecked(self, source: &HipStr<'borrow, B>) -> Self::Output;
}

/// Seals the pattern traits (see the [module](self) documentation).
mod sealed {
    /// Implemented by the crate's patterns only.
    pub trait Pattern {}

    /// Implemented by the crate's pattern pieces only.
    #[cfg_attr(
        not(feature = "hip"),
        allow(dead_code, reason = "for the 3-word representation")
    )]
    pub trait Adopt {}
}

#[cfg(feature = "hip")]
impl sealed::Adopt for &str {}

#[cfg(feature = "hip")]
impl<'borrow, B: Backend> Adopt<'borrow, B> for &str {
    type Output = HipStr<'borrow, B>;
    #[inline]
    unsafe fn adopt_unchecked(self, source: &HipStr<'borrow, B>) -> Self::Output {
        // SAFETY: precondition
        unsafe { source.slice_ref_unchecked(self) }
    }
}

#[cfg(feature = "hip")]
impl sealed::Adopt for (usize, &str) {}

#[cfg(feature = "hip")]
impl<'borrow, B: Backend> Adopt<'borrow, B> for (usize, &str) {
    type Output = (usize, HipStr<'borrow, B>);
    #[inline]
    unsafe fn adopt_unchecked(self, source: &HipStr<'borrow, B>) -> Self::Output {
        // SAFETY: precondition
        (self.0, unsafe { source.slice_ref_unchecked(self.1) })
    }
}

#[cfg(feature = "hip")]
/// Iterator over the pieces of a [`HipStr`](crate::HipStr) found by a
/// [`Pattern`] (or by a `str` method), as shared slices.
///
/// It borrows the haystack, so the source cannot be edited while the iterator
/// is alive. Pieces of a borrowed value are slices of it; pieces of a shared
/// heap value share its buffer only when longer than the inline capacity
/// (short pieces are copied inline, as are pieces of an inline value), and the
/// `Unique` backend copies. It is a `DoubleEndedIterator` when the pattern's
/// iterator is.
///
/// # Examples
///
/// ```
/// use hipstr::HipStr;
///
/// let path = HipStr::borrowed("usr/local/bin");
/// let mut parts = path.split('/');
/// assert_eq!(parts.next(), Some("usr".into()));
/// assert_eq!(parts.next_back(), Some("bin".into()));
/// assert_eq!(parts.next(), Some("local".into()));
/// assert!(parts.next().is_none() && parts.next_back().is_none());
///
/// // a piece of a borrowed value is the haystack's own bytes, not a copy
/// let first = path.split('/').next().unwrap();
/// assert_eq!(first.as_ptr(), path.as_ptr());
/// ```
#[cfg(feature = "hip")]
#[must_use]
pub struct IterWrapper<'haystack, 'borrow, B, I>
where
    B: Backend,
{
    source: &'haystack HipStr<'borrow, B>,
    inner: I,
}

#[cfg(feature = "hip")]
impl<B, I: Clone> Clone for IterWrapper<'_, '_, B, I>
where
    B: Backend,
{
    fn clone(&self) -> Self {
        Self {
            source: self.source,
            inner: self.inner.clone(),
        }
    }
}

#[cfg(feature = "hip")]
impl<'haystack, 'borrow, B, I> IterWrapper<'haystack, 'borrow, B, I>
where
    B: Backend,
{
    pub(crate) const fn new(source: &'haystack HipStr<'borrow, B>, inner: I) -> Self {
        Self { source, inner }
    }
}

#[cfg(feature = "hip")]
impl<'borrow, B, S> Iterator for IterWrapper<'_, 'borrow, B, S>
where
    B: Backend,
    S: Iterator,
    S::Item: Adopt<'borrow, B>,
{
    type Item = <S::Item as Adopt<'borrow, B>>::Output;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.inner
            .next()
            // SAFETY: the items come from a sealed pattern or a `str` iterator
            // over `source`: pieces of it
            .map(|item| unsafe { item.adopt_unchecked(self.source) })
    }
}

#[cfg(feature = "hip")]
impl<'borrow, B, S> DoubleEndedIterator for IterWrapper<'_, 'borrow, B, S>
where
    B: Backend,
    S: Iterator + DoubleEndedIterator,
    S::Item: Adopt<'borrow, B>,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.inner
            .next_back()
            // SAFETY: the items come from a sealed pattern or a `str` iterator
            // over `source`: pieces of it
            .map(|item| unsafe { item.adopt_unchecked(self.source) })
    }
}

/// A pattern for the splitting, matching and trimming methods of
/// `HipStr` (see the [module](self) documentation; the splitting methods on
/// `HipStr` require the `hip` feature).
pub trait Pattern: Sized + sealed::Pattern {
    /// The iterator of [`split`](Self::split).
    type Split<'a>;
    /// Like [`str::split`].
    fn split(self, haystack: &str) -> Self::Split<'_>;

    /// The iterator of [`split_inclusive`](Self::split_inclusive).
    type SplitInclusive<'a>;
    /// Like [`str::split_inclusive`].
    fn split_inclusive(self, haystack: &str) -> Self::SplitInclusive<'_>;

    /// The iterator of [`split_terminator`](Self::split_terminator).
    type SplitTerminator<'a>;
    /// Like [`str::split_terminator`].
    fn split_terminator(self, haystack: &str) -> Self::SplitTerminator<'_>;

    /// The iterator of [`splitn`](Self::splitn).
    type SplitN<'a>;
    /// Like [`str::splitn`].
    fn splitn(self, n: usize, haystack: &str) -> Self::SplitN<'_>;
    /// Like [`str::split_once`].
    fn split_once(self, haystack: &str) -> Option<(&str, &str)>;

    /// The iterator of [`matches`](Self::matches).
    type Matches<'a>;
    /// Like [`str::matches`].
    fn matches(self, haystack: &str) -> Self::Matches<'_>;

    /// The iterator of [`match_indices`](Self::match_indices).
    type MatchIndices<'a>: Iterator<Item = (usize, &'a str)>;
    /// Like [`str::match_indices`].
    fn match_indices(self, haystack: &str) -> Self::MatchIndices<'_>;

    /// Like [`str::trim_start_matches`].
    fn trim_start_matches(self, s: &str) -> &str;

    /// Like [`str::strip_prefix`].
    fn strip_prefix(self, haystack: &str) -> Option<&str>;
}

/// A [`Pattern`] that can also search from the end, for `rsplit*`, `rmatches`,
/// `rmatch_indices`, `strip_suffix` and `trim_end_matches`.
///
/// Every pattern type implements it.
pub trait ReversePattern: Pattern {
    /// Like [`str::strip_suffix`].
    fn strip_suffix(self, haystack: &str) -> Option<&str>;

    /// Like [`str::trim_end_matches`].
    fn trim_end_matches(self, haystack: &str) -> &str;

    /// The iterator of [`rsplit`](Self::rsplit).
    type RSplit<'a>;
    /// Like [`str::rsplit`].
    fn rsplit(self, haystack: &str) -> Self::RSplit<'_>;

    /// The iterator of [`rsplit_terminator`](Self::rsplit_terminator).
    type RSplitTerminator<'a>;
    /// Like [`str::rsplit_terminator`].
    fn rsplit_terminator(self, haystack: &str) -> Self::RSplitTerminator<'_>;

    /// The iterator of [`rsplitn`](Self::rsplitn).
    type RSplitN<'a>;
    /// Like [`str::rsplitn`].
    fn rsplitn(self, n: usize, haystack: &str) -> Self::RSplitN<'_>;

    /// Like [`str::rsplit_once`].
    fn rsplit_once(self, haystack: &str) -> Option<(&str, &str)>;

    /// The iterator of [`rmatches`](Self::rmatches).
    type RMatches<'a>;
    /// Like [`str::rmatches`].
    fn rmatches(self, haystack: &str) -> Self::RMatches<'_>;

    /// The iterator of [`rmatch_indices`](Self::rmatch_indices).
    type RMatchIndices<'a>;
    /// Like [`str::rmatch_indices`].
    fn rmatch_indices(self, haystack: &str) -> Self::RMatchIndices<'_>;
}

/// A [`ReversePattern`] that can search from both ends at once, for
/// `HipStr::trim_matches`.
///
/// Only `char`, `&[char]`, `&[char; N]`, `[char; N]` and `FnMut(char) -> bool`
/// closures implement it (std's double-ended searchers): `s.trim_matches("--")`
/// does not compile, `s.trim_matches('-')` and `s.trim_matches(&['-', '_'][..])`
/// do.
pub trait DoubleEndedPattern: ReversePattern {
    /// Like [`str::trim_matches`].
    fn trim_matches(self, s: &str) -> &str;
}

macro_rules! impl_pat {
    (reverse $( < $( $gl:lifetime ),* $(,)? > <$($gt:ident),* $(,)?> <$(const $gc:ident: $gct:ty),* $(,)?> )? for $t:ty $(where $($w:tt)*)?) => {
        impl_pat!(
            $( < $( $gl ),* > < $( $gt ),* > <$(const  $gc : $gct ),* > )?
            for $t $(where $($w)* )?
        );

        impl$(<$($gl,)* $($gt,)* $( const $gc: $gct, )* >)? ReversePattern for $t $(where $($w)*)? {
            fn strip_suffix(self, haystack: &str) -> Option<&str>{
                haystack.strip_suffix(self)
            }

            fn trim_end_matches(self, haystack: &str) -> &str {
                haystack.trim_end_matches(self)
            }

            type RSplit<'haystack> = core::str::RSplit<'haystack, Self>;
            #[inline]
            fn rsplit(self, haystack: &str) -> Self::RSplit<'_> {
                haystack.rsplit(self)
            }

            type RSplitTerminator<'haystack> = core::str::RSplitTerminator<'haystack, Self>;
            #[inline]
            fn rsplit_terminator(self, haystack: &str) -> Self::RSplitTerminator<'_> {
                haystack.rsplit_terminator(self)
            }

            type RSplitN<'haystack> = core::str::RSplitN<'haystack, Self>;
            #[inline]
            fn rsplitn(self, n:usize, haystack: &str) -> Self::RSplitN<'_> {
                haystack.rsplitn(n, self)
            }

            #[inline]
            fn rsplit_once(self, haystack: &str) -> Option<(&str, &str)> {
                haystack.rsplit_once(self)
            }

            type RMatches<'haystack> = core::str::RMatches<'haystack, Self>;
            #[inline]
            fn rmatches(self, haystack: &str) -> Self::RMatches<'_> {
                haystack.rmatches(self)
            }

            type RMatchIndices<'haystack> = core::str::RMatchIndices<'haystack, Self>;
            #[inline]
            fn rmatch_indices(self, haystack: &str) -> Self::RMatchIndices<'_> {
                haystack.rmatch_indices(self)
            }

        }
    };
    (double_ended $( < $( $gl:lifetime ),* $(,)? > <$($gt:ident),* $(,)?> <$(const $gc:ident: $gct:ty),* $(,)?> )? for $t:ty $(where $($w:tt)*)?) => {
        impl_pat!(reverse
            $( < $( $gl ),* > < $( $gt ),* > <$(const  $gc : $gct ),* > )?
            for $t $(where $($w)* )?
        );

        impl$(<$($gl,)* $($gt,)* $( const $gc: $gct, )* >)? DoubleEndedPattern for $t $(where $($w)*)? {
            fn trim_matches(self, haystack: &str) -> &str {
                haystack.trim_matches(self)
            }
        }
    };
    ($( < $( $gl:lifetime ),* $(,)? > <$($gt:ident),* $(,)?> <$(const $gc:ident: $gct:ty),* $(,)?> )? for $t:ty $(where $($w:tt)*)?) => {
        impl$(<$($gl,)* $($gt,)* $( const $gc: $gct, )* >)? sealed::Pattern for $t $(where $($w)*)? {}

        impl$(<$($gl,)* $($gt,)* $( const $gc: $gct, )* >)? Pattern for $t $(where $($w)*)? {
            type Split<'haystack> = core::str::Split<'haystack, Self>;
            #[inline]
            fn split(self, haystack: &str) -> Self::Split<'_> {
                haystack.split(self)
            }

            type SplitInclusive<'haystack> = core::str::SplitInclusive<'haystack, Self>;
            #[inline]
            fn split_inclusive(self, haystack: &str) -> Self::SplitInclusive<'_> {
                haystack.split_inclusive(self)
            }

            type SplitTerminator<'haystack> = core::str::SplitTerminator<'haystack, Self>;
            #[inline]
            fn split_terminator(self, haystack: &str) -> Self::SplitTerminator<'_> {
                haystack.split_terminator(self)
            }
            type SplitN<'haystack> = core::str::SplitN<'haystack, Self>;
            #[inline]
            fn splitn(self, n:usize, haystack: &str) -> Self::SplitN<'_> {
                haystack.splitn(n, self)
            }

            #[inline]
            fn split_once(self, haystack: &str) -> Option<(&str, &str)> {
                haystack.split_once(self)
            }
            type Matches<'haystack> = core::str::Matches<'haystack, Self>;
            #[inline]
            fn matches(self, haystack: &str) -> Self::Matches<'_> {
                haystack.matches(self)
            }

            type MatchIndices<'haystack> = core::str::MatchIndices<'haystack, Self>;
            #[inline]
            fn match_indices(self, haystack: &str) -> Self::MatchIndices<'_> {
                haystack.match_indices(self)
            }

            #[inline]
            fn trim_start_matches(self, haystack: &str) -> &str {
                haystack.trim_start_matches(self)
            }


            #[inline]
            fn strip_prefix(self, haystack: &str) -> Option<&str> {
                haystack.strip_prefix(self)
            }
        }
    };
}

impl_pat!(reverse <'a> <> <> for &'a str);
impl_pat!(reverse <'a, 'b> <> <> for &'a &'b str);
impl_pat!(reverse <'a> <> <> for &'a String);
impl_pat!(double_ended for char);
impl_pat!(double_ended <'a> <> <> for &'a [char]);
impl_pat!(double_ended <'a> <F> <> for F where F: (FnMut(char) -> bool) + Sized);
impl_pat!(double_ended <'a> <> <const N: usize> for &'a [char; N]);
impl_pat!(double_ended <> <> <const N: usize> for [char; N]);

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use alloc::vec::Vec;

    use crate::HipStr;

    /// Array-of-char patterns work both by value and by reference, and are
    /// double-ended like std's.
    #[test]
    fn char_array_patterns() {
        let s = HipStr::from("a,b;c");
        let parts: Vec<HipStr> = s.split([',', ';']).collect();
        assert_eq!(parts, ["a", "b", "c"]);
        let parts: Vec<HipStr> = s.split(&[',', ';']).collect();
        assert_eq!(parts, ["a", "b", "c"]);

        let t = HipStr::from("--x__");
        assert_eq!(t.trim_matches(['-', '_']), "x");
        assert_eq!(t.trim_matches(&['-', '_']), "x");
    }
}
