//! Platform strings: [`HipOsStr`], [`SmallOsStr`], [`TinyOsStr`].
//!
//! An OS string holds the platform's encoding of a string (WTF-8 on Windows,
//! arbitrary bytes elsewhere), so its bytes are not necessarily UTF-8. The API
//! mirrors `OsString`, the values dereference to `OsStr`, `to_str` is the
//! checked way to read them as text, and `to_str_lossy` replaces whatever is
//! not UTF-8. Conversions keep the storage: `OsString::from` hands back the
//! adopted buffer, and `From`/`TryFrom` conversions pass the same bytes to
//! another family.
//!
//! The three sizes trade the same things as the string ones (see the
//! [three sizes](crate#three-sizes) table). The aliases here are generic over
//! the [backend](crate::backend); [`HipOsStr`][crate::HipOsStr] at the crate
//! root is the thread-safe `Arc` one.
//!
//! This family needs `std`: the `osstr` feature enables it (`path` enables
//! `osstr`). `mutate` returns a [`HipMut`] guard that edits the value in place
//! (`push`, `make_ascii_lowercase`, …), like an `OsString`. Values that never
//! allocate are in [`inline`](crate::inline), as
//! [`InlineOsStr`](crate::InlineOsStr).
//!
//! # Examples
//!
//! ```
//! use std::ffi::OsStr;
//!
//! use hipstr::HipOsStr;
//!
//! // A `const` borrowed literal: no allocation, no copy.
//! const CONFIG: HipOsStr = HipOsStr::from_static("config");
//! assert_eq!(CONFIG, OsStr::new("config"));
//!
//! // `push` appends like `OsString::push`: no separator is added.
//! let mut name = HipOsStr::from("cargo");
//! name.push(".toml");
//! assert_eq!(name, OsStr::new("cargo.toml"));
//!
//! // The bytes are the platform's, not necessarily UTF-8: `to_str` is the
//! // checked way to read them as text.
//! assert_eq!(name.to_str(), Some("cargo.toml"));
//! ```
//!

#![doc = os_string_hip!()]
#![doc = os_string_small!()]
#![doc = os_string_tiny!()]
#![doc = hip_os_str!("crate::HipOsStr")]
#![allow(
    clippy::redundant_pub_crate,
    private_bounds,
    reason = "crate-internal items are `pub(crate)`; the operations are behind crate-private traits"
)]

use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;
use std::ffi::{OsStr, OsString};
use std::path::Path;

use super::enc::{self, Str};
use super::family::impl_std_glue;
use super::hip::Hip;
pub use crate::hip_mut::HipMut;

#[cfg(test)]
mod tests;

/// WTF-8 (the encoding of Windows OS strings) helpers; compiled for tests on
/// every platform.
#[cfg(any(windows, test))]
pub(crate) mod wtf8 {
    /// The surrogate encoded by the 3 bytes `b` (`ED A0..BF 80..BF`), if any.
    const fn surrogate(b: [u8; 3]) -> Option<u32> {
        match b {
            [0xED, b1 @ 0xA0..=0xBF, b2 @ 0x80..=0xBF] => {
                Some(0xD000 | ((b1 & 0x3F) as u32) << 6 | (b2 & 0x3F) as u32)
            }
            _ => None,
        }
    }

    /// If `head` ends with a lone high surrogate and `tail` starts with a
    /// lone low one, the 4-byte UTF-8 encoding of the code point they form
    /// (to replace those 6 bytes).
    #[allow(
        clippy::cast_possible_truncation,
        reason = "each value is masked to fit its byte (cp < 0x110000)"
    )]
    pub fn join_surrogates(head: &[u8], tail: &[u8]) -> Option<[u8; 4]> {
        let hi = surrogate(*head.last_chunk()?)?;
        let lo = surrogate(*tail.first_chunk()?)?;
        if !(0xD800..0xDC00).contains(&hi) || !(0xDC00..0xE000).contains(&lo) {
            return None;
        }
        let cp = 0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00);
        Some([
            0xF0 | (cp >> 18) as u8,
            0x80 | (cp >> 12 & 0x3F) as u8,
            0x80 | (cp >> 6 & 0x3F) as u8,
            0x80 | (cp & 0x3F) as u8,
        ])
    }

    #[cfg(test)]
    #[cfg_attr(coverage_nightly, coverage(off))]
    mod tests {
        use super::*;

        // U+1F600 = D83D DE00
        const HI: [u8; 3] = [0xED, 0xA0, 0xBD];
        const LO: [u8; 3] = [0xED, 0xB8, 0x80];

        #[test]
        fn joins_a_split_pair() {
            let joined =
                join_surrogates(&[b'a', HI[0], HI[1], HI[2]], &[LO[0], LO[1], LO[2], b'b']);
            assert_eq!(joined, Some(*"\u{1F600}".as_bytes().first_chunk().unwrap()));
        }

        #[test]
        fn leaves_the_rest() {
            assert_eq!(join_surrogates(&HI, b"x"), None, "lone high");
            assert_eq!(join_surrogates(b"x", &LO), None, "lone low");
            assert_eq!(join_surrogates(&LO, &HI), None, "reversed");
            assert_eq!(join_surrogates(&HI, &HI), None, "two highs");
            assert_eq!(join_surrogates(&LO, &LO), None, "two lows");
            // U+D7FF (ED 9F BF) is not a surrogate
            assert_eq!(join_surrogates(&[0xED, 0x9F, 0xBF], &LO), None);
            assert_eq!(join_surrogates(&HI, &[0xED, 0xB8]), None, "short tail");
            assert_eq!(join_surrogates(&HI, b"xyz"), None, "not a surrogate");
            assert_eq!(join_surrogates(&[0xA0, 0xBD], &LO), None, "short head");
            assert_eq!(join_surrogates(b"", b""), None);
            // a well-formed 4-byte code point is not split
            assert_eq!(join_surrogates("\u{1F600}".as_bytes(), &LO), None);
        }
    }
}

super::generic_aliases!(
    enc::OsStr,
    HipOsStr,
    SmallOsStr,
    TinyOsStr,
    "platform string"
);

impl_std_glue!(enc::OsStr, OsStr, OsString);

/// `const` accessors, per representation (`as_os_str` cannot be `const`:
/// std's conversions from bytes are not, and `OsStr`'s layout is not
/// guaranteed).
macro_rules! impl_const_os_str {
    ($(#[$m:meta] [$($lt:lifetime)?] $repr:ty),* $(,)?) => {$(
        #[$m]
        impl<$($lt,)? B: super::backend::Backend> Hip<enc::OsStr, $repr> {
            /// The encoded bytes (see [`OsStr::as_encoded_bytes`]).
            #[inline]
            #[must_use]
            pub const fn as_encoded_bytes(&self) -> &[u8] {
                self.repr().as_slice()
            }
        }
    )*};
}

crate::repr::for_each_repr!(impl_const_os_str);

impl<'a, R: crate::repr::ReprOps<'a>> AsRef<Path> for Hip<enc::OsStr, R> {
    #[inline]
    fn as_ref(&self) -> &Path {
        Path::new(self.as_inner())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<String> for Hip<enc::OsStr, R> {
    /// Adopts the buffer when it does not fit inline for the 3-word types;
    /// the 2- and 1-word types copy it into their own buffer.
    #[inline]
    fn from(value: String) -> Self {
        Self::from_owned(value.into())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Box<str>> for Hip<enc::OsStr, R> {
    #[inline]
    fn from(value: Box<str>) -> Self {
        Self::from(String::from(value))
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&String> for Hip<enc::OsStr, R> {
    /// Copies the value.
    #[inline]
    fn from(value: &String) -> Self {
        Self::from(value.as_str())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&Path> for Hip<enc::OsStr, R> {
    /// Copies the value.
    #[inline]
    fn from(value: &Path) -> Self {
        Self::from(value.as_os_str())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&std::path::PathBuf> for Hip<enc::OsStr, R> {
    /// Copies the value.
    #[inline]
    fn from(value: &std::path::PathBuf) -> Self {
        Self::from(value.as_path())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Cow<'a, str>> for Hip<enc::OsStr, R> {
    /// Borrows `Cow::Borrowed` (copies if the representation cannot borrow).
    #[inline]
    fn from(value: Cow<'a, str>) -> Self {
        match value {
            Cow::Borrowed(s) => Self::from_inner_borrowed(OsStr::new(s)),
            Cow::Owned(s) => Self::from(s),
        }
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<enc::OsStr, R>> for Vec<u8> {
    /// The encoded bytes, O(1) when the value uniquely owns an adopted buffer.
    #[inline]
    fn from(value: Hip<enc::OsStr, R>) -> Self {
        OsString::from(value).into_encoded_bytes()
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> Hip<enc::OsStr, R> {
    /// Extracts an [`OsStr`] slice of the entire `HipOsStr`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// # use std::ffi::OsStr;
    /// let s = HipOsStr::from("foobar");
    ///
    /// assert_eq!(OsStr::new("foobar"), s.as_os_str());
    /// ```
    #[inline]
    #[must_use]
    pub fn as_os_str(&self) -> &OsStr {
        self.as_inner()
    }

    /// Appends a given string slice onto the end of this `HipOsStr`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// # use std::ffi::OsStr;
    /// let mut s = HipOsStr::from("cork");
    /// s.push("screw");
    /// assert_eq!(s, OsStr::new("corkscrew"));
    /// ```
    #[inline]
    pub fn push(&mut self, addition: impl AsRef<OsStr>) {
        ops::push(self, addition.as_ref());
    }

    /// Converts encoded bytes into an OS string, adopting the buffer (see
    /// `OsString::from_encoded_bytes_unchecked`).
    ///
    /// # Safety
    ///
    /// Same as `OsString::from_encoded_bytes_unchecked`: the bytes must come
    /// from `as_encoded_bytes` / `into_encoded_bytes` of OS strings on the
    /// same platform and Rust version, possibly concatenated or split at
    /// valid boundaries.
    #[inline]
    #[must_use]
    pub unsafe fn from_encoded_bytes_unchecked(bytes: Vec<u8>) -> Self {
        // SAFETY: precondition
        Self::from_owned(unsafe { OsString::from_encoded_bytes_unchecked(bytes) })
    }

    /// Adopts encoded bytes as they are: no check, no copy, and a borrowed,
    /// inline or shared value stays so. The checked conversion is
    /// [`Hip::try_convert`]; the safe one back is
    /// [`Hip::convert`].
    ///
    /// # Safety
    ///
    /// Same as `OsStr::from_encoded_bytes_unchecked`: the bytes must come
    /// from `as_encoded_bytes` / `into_encoded_bytes` of OS strings on the
    /// same platform and Rust version, possibly concatenated or split at
    /// valid boundaries, or be valid UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// # use std::ffi::OsStr;
    /// use hipstr::{HipBytes, HipOsStr};
    ///
    /// let bytes = HipBytes::from(OsStr::new("config").as_encoded_bytes());
    /// // SAFETY: the bytes of an OS string
    /// let os = unsafe { HipOsStr::from_encoded_unchecked(bytes) };
    /// assert_eq!(os, OsStr::new("config"));
    /// ```
    ///
    /// As in std, there is no path version: convert the OS string, which
    /// keeps the representation too.
    ///
    /// ```
    /// # use std::path::Path;
    /// use hipstr::{HipBytes, HipOsStr, HipPath};
    ///
    /// let bytes = HipBytes::from(Path::new("a/b").as_os_str().as_encoded_bytes());
    /// // SAFETY: the bytes of a path
    /// let path: HipPath = unsafe { HipOsStr::from_encoded_unchecked(bytes) }.into();
    /// assert_eq!(path, Path::new("a/b"));
    /// ```
    ///
    #[doc = hip_try_convert!()]
    #[doc = hip_convert!()]
    #[inline]
    #[must_use]
    pub const unsafe fn from_encoded_unchecked(bytes: Hip<enc::Bytes, R>) -> Self {
        // SAFETY: precondition; same representation, no terminator either way
        unsafe { Self::from_repr(bytes.into_repr()) }
    }

    /// Converts into its encoded bytes (see `OsString::into_encoded_bytes`).
    ///
    /// For a conversion to `HipBytes` keeping the storage, use
    /// `HipBytes::from(hip_os_str)`.
    #[inline]
    #[must_use]
    pub fn into_encoded_bytes(self) -> Vec<u8> {
        OsString::from(self).into_encoded_bytes()
    }

    /// Leaks the OS string, returning a mutable reference to it (see
    /// `OsString::leak`).
    #[inline]
    #[must_use]
    pub fn leak<'b>(self) -> &'b mut OsStr {
        OsString::from(self).leak()
    }

    /// Converts ASCII letters to lowercase in place (see
    /// `OsStr::make_ascii_lowercase`), copying a borrowed or shared value
    /// first when a byte changes.
    #[inline]
    pub fn make_ascii_lowercase(&mut self) {
        if self.as_encoded_bytes().iter().any(u8::is_ascii_uppercase) {
            // SAFETY: ASCII bytes stand alone in the platform encoding (as in
            // std's own implementation): changing their case keeps it valid
            unsafe { self.bytes_mut() }.make_ascii_lowercase();
        }
    }

    /// Converts ASCII letters to uppercase in place (see
    /// `OsStr::make_ascii_uppercase`), copying a borrowed or shared value
    /// first when a byte changes.
    #[inline]
    pub fn make_ascii_uppercase(&mut self) {
        if self.as_encoded_bytes().iter().any(u8::is_ascii_lowercase) {
            // SAFETY: see `make_ascii_lowercase`
            unsafe { self.bytes_mut() }.make_ascii_uppercase();
        }
    }

    /// The lowercase ASCII equivalent of this value (see
    /// [`OsStr::to_ascii_lowercase`]), as a new `HipOsStr` rather than an
    /// `OsString`.
    ///
    /// ASCII letters `A` to `Z` are mapped to `a` to `z`; non-ASCII bytes are
    /// unchanged.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// let s = HipOsStr::from("Art/ÉXAMPLE");
    /// assert_eq!(s.to_ascii_lowercase(), "art/Éxample");
    /// ```
    #[inline]
    #[must_use]
    pub fn to_ascii_lowercase(&self) -> Self {
        let mut result = self.clone();
        result.make_ascii_lowercase();
        result
    }

    /// The uppercase ASCII equivalent of this value (see
    /// [`OsStr::to_ascii_uppercase`]), as a new `HipOsStr` rather than an
    /// `OsString`.
    ///
    /// ASCII letters `a` to `z` are mapped to `A` to `Z`; non-ASCII bytes are
    /// unchanged.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// let s = HipOsStr::from("Art/éxample");
    /// assert_eq!(s.to_ascii_uppercase(), "ART/éXAMPLE");
    /// ```
    #[inline]
    #[must_use]
    pub fn to_ascii_uppercase(&self) -> Self {
        let mut result = self.clone();
        result.make_ascii_uppercase();
        result
    }

    /// The string slice, if valid UTF-8.
    #[inline]
    #[must_use]
    pub fn to_str(&self) -> Option<&str> {
        self.as_os_str().to_str()
    }

    /// Lossy conversion to a string.
    #[inline]
    #[must_use]
    pub fn to_string_lossy(&self) -> alloc::borrow::Cow<'_, str> {
        self.as_os_str().to_string_lossy()
    }

    /// Returns the borrowed slice if this `HipOsStr` is actually borrowed,
    /// `None` otherwise.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// # use std::ffi::OsStr;
    /// let abc: &'static OsStr = OsStr::new("abc");
    /// let s = HipOsStr::borrowed(abc);
    /// let c: Option<&'static OsStr> = s.as_borrowed();
    /// assert_eq!(c, Some(abc));
    /// assert!(std::ptr::eq(abc, c.unwrap()));
    ///
    /// let s2 = HipOsStr::from(abc);
    /// assert!(s2.as_borrowed().is_none());
    /// ```
    #[inline]
    #[must_use]
    pub fn as_borrowed(&self) -> Option<&'a OsStr> {
        self.borrowed_inner()
    }

    /// Converts `self` into a string slice with the `'borrow` lifetime if this
    /// `HipOsStr` is backed by a borrow.
    ///
    /// # Errors
    ///
    /// Returns `Err(self)` if this `HipOsStr` is not borrowed.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// # use std::ffi::OsStr;
    /// let borrowed: &'static OsStr= "hipstr".as_ref();
    /// let s = HipOsStr::borrowed(borrowed);
    /// let c = s.into_borrowed();
    /// assert_eq!(c, Ok(borrowed));
    /// assert!(std::ptr::eq(borrowed, c.unwrap()));
    /// ```
    #[inline]
    pub fn into_borrowed(self) -> Result<&'a OsStr, Self> {
        self.borrowed_inner().map_or_else(|| Err(self), Ok)
    }

    /// Converts a `HipOsStr` to a `HipStr`.
    ///
    /// Any non-Unicode sequences are replaced with
    /// [`U+FFFD REPLACEMENT CHARACTER`][U+FFFD].
    ///
    /// [U+FFFD]: std::char::REPLACEMENT_CHARACTER
    ///
    /// # Examples
    ///
    /// Calling `to_str_lossy` on an `HipOsStr` with invalid unicode:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// // Note, due to differences in how Unix and Windows represent strings,
    /// // we are forced to complicate this example, setting up example `HipOsStr`s
    /// // with different source data and via different platform extensions.
    /// // Understand that in reality you could end up with such example invalid
    /// // sequences simply through collecting user command line arguments, for
    /// // example.
    ///
    /// #[cfg(unix)] {
    ///     use std::ffi::OsStr;
    ///     use std::os::unix::ffi::OsStrExt;
    ///
    ///     // Here, the values 0x66 and 0x6f correspond to 'f' and 'o'
    ///     // respectively. The value 0x80 is a lone continuation byte, invalid
    ///     // in a UTF-8 sequence.
    ///     let source = [0x66, 0x6f, 0x80, 0x6f];
    ///     let os_str = OsStr::from_bytes(&source[..]);
    ///     let hip_os_str = HipOsStr::from(os_str);
    ///
    ///     assert_eq!(hip_os_str.to_str_lossy(), "fo�o");
    /// }
    /// #[cfg(windows)] {
    ///     use std::ffi::OsString;
    ///     use std::os::windows::prelude::*;
    ///
    ///     // Here the values 0x0066 and 0x006f correspond to 'f' and 'o'
    ///     // respectively. The value 0xD800 is a lone surrogate half, invalid
    ///     // in a UTF-16 sequence.
    ///     let source = [0x0066, 0x006f, 0xD800, 0x006f];
    ///     let os_string = OsString::from_wide(&source[..]);
    ///     let hip_os_str = HipOsStr::from(os_string);
    ///
    ///     assert_eq!(hip_os_str.to_str_lossy(), "fo�o");
    /// }
    /// ```
    #[cfg(feature = "str")]
    #[must_use]
    pub fn to_str_lossy(&self) -> Hip<Str, R> {
        match self.as_os_str().to_string_lossy() {
            // SAFETY: valid UTF-8
            Cow::Borrowed(_) => unsafe { Hip::from_repr(self.repr().clone()) },
            // SAFETY: valid UTF-8
            Cow::Owned(s) => unsafe { Hip::from_repr(R::from_vec(s.into_bytes())) },
        }
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<Hip<enc::OsStr, R>> for String {
    type Error = crate::convert::ConvertError<Hip<enc::OsStr, R>, core::str::Utf8Error>;

    /// Checks UTF-8 and preserves the original OS string on failure.
    ///
    /// # Errors
    ///
    /// Returns a [`ConvertError`](crate::ConvertError) with the original
    /// `HipOsStr` (`into_source`) and a [`Utf8Error`](core::str::Utf8Error)
    /// (`reason`) if the bytes are not valid UTF-8.
    #[inline]
    fn try_from(value: Hip<enc::OsStr, R>) -> Result<Self, Self::Error> {
        if let Err(reason) = core::str::from_utf8(value.as_os_str().as_encoded_bytes()) {
            return Err(crate::convert::ConvertError::new(value, reason));
        }
        // SAFETY: checked UTF-8, same encoding of bytes
        let string = unsafe { Hip::<Str, R>::from_repr(value.into_repr()) };
        Ok(Self::from(string))
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&str> for Hip<enc::OsStr, R> {
    #[inline]
    fn from(value: &str) -> Self {
        Self::from_inner(OsStr::new(value))
    }
}

#[cfg(feature = "hip")]
impl<'a, B: super::backend::Backend> Hip<enc::OsStr, super::repr::Wide<'a, B>> {
    /// Creates a new `HipOsStr` from a `'static` string slice without copying
    /// the slice.
    ///
    /// This is the `const` shorthand for string literals. For a `'static`
    /// `OsStr` (or any other `AsRef<OsStr>` value), use
    /// [`borrowed`](Self::borrowed), which is not `const` because std's
    /// OS-string encoding accessors are not `const`.
    ///
    /// # Representation
    ///
    /// The created `HipOsStr` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// let s = HipOsStr::from_static("hello");
    /// assert_eq!(s.len(), 5);
    /// ```
    #[inline]
    #[must_use]
    pub const fn from_static(value: &'static str) -> Self {
        Self::from_repr_const(super::repr::Wide::borrowed(value.as_bytes()))
    }

    /// Creates a new `HipOsStr` from an OS string slice without copying the
    /// slice.
    ///
    /// Requires only `impl AsRef<OsStr>`: it accepts `&str`, `&OsStr`, and
    /// `&Path` for instance.
    ///
    /// Passing a `'static` `OsStr` yields a `'static` value as well. To create
    /// a `HipOsStr` from a `'static` string literal `const`-ly, see
    /// [`from_static`]; `borrowed` itself is not `const` because `AsRef`
    /// conversion is not const.
    ///
    /// # Representation
    ///
    /// The created `HipOsStr` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// # use std::ffi::OsStr;
    /// let s = HipOsStr::borrowed("hello");
    /// assert_eq!(s.len(), 5);
    ///
    /// let os: &'static OsStr = OsStr::new("static");
    /// let s: HipOsStr<'static> = HipOsStr::borrowed(os);
    /// assert_eq!(s, os);
    /// ```
    ///
    #[doc = os_str_from_static!()]
    #[inline]
    #[must_use]
    pub fn borrowed(value: &'a (impl AsRef<OsStr> + ?Sized)) -> Self {
        Self::from_inner_borrowed(value.as_ref())
    }
}

#[cfg(feature = "small")]
impl<'a, B: super::backend::Backend> Hip<enc::OsStr, super::repr::Small<'a, B>> {
    /// Creates a new `HipOsStr` from a `'static` string slice without copying
    /// the slice.
    ///
    /// This is the `const` shorthand for string literals. For a `'static`
    /// `OsStr` (or any other `AsRef<OsStr>` value), use
    /// [`borrowed`](Self::borrowed), which is not `const` because std's
    /// OS-string encoding accessors are not `const`.
    ///
    /// # Representation
    ///
    /// The created `HipOsStr` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// let s = HipOsStr::from_static("hello");
    /// assert_eq!(s.len(), 5);
    /// ```
    #[inline]
    #[must_use]
    pub const fn from_static(value: &'static str) -> Self {
        Self::from_repr_const(super::repr::Small::borrowed(value.as_bytes()))
    }

    /// Creates a new `HipOsStr` from an OS string slice without copying the
    /// slice.
    ///
    /// Requires only `impl AsRef<OsStr>`: it accepts `&str`, `&OsStr`, and
    /// `&Path` for instance.
    ///
    /// Passing a `'static` `OsStr` yields a `'static` value as well. To create
    /// a `HipOsStr` from a `'static` string literal `const`-ly, see
    /// [`from_static`]; `borrowed` itself is not `const` because `AsRef`
    /// conversion is not const.
    ///
    /// # Representation
    ///
    /// The created `HipOsStr` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipOsStr;
    /// # use std::ffi::OsStr;
    /// let s = HipOsStr::borrowed("hello");
    /// assert_eq!(s.len(), 5);
    ///
    /// let os: &'static OsStr = OsStr::new("static");
    /// let s: HipOsStr<'static> = HipOsStr::borrowed(os);
    /// assert_eq!(s, os);
    /// ```
    ///
    #[doc = os_str_from_static!()]
    #[inline]
    #[must_use]
    pub fn borrowed(value: &'a (impl AsRef<OsStr> + ?Sized)) -> Self {
        Self::from_inner_borrowed(value.as_ref())
    }
}

/// The OS string operations, once for [`Hip`] and [`HipMut`] (see
/// [`Buf`](crate::buf::Buf)).
pub(crate) mod ops {
    use std::ffi::OsStr;

    use crate::buf::Buf;
    use crate::enc;

    /// Appends an OS string (see `OsString::push`).
    pub(crate) fn push<B: Buf<E = enc::OsStr>>(b: &mut B, addition: &OsStr) {
        let addition = addition.as_encoded_bytes();
        // WTF-8 (Windows): a lone high surrogate at the end and a lone low
        // one at the start join into one code point, as `OsString::push` does
        #[cfg(windows)]
        if let Some(joined) = super::wtf8::join_surrogates(b.bytes(), addition) {
            let len = b.bytes().len();
            // SAFETY: the 3-byte surrogates at the junction replaced by the
            // 4-byte encoding of their code point: well-formed WTF-8
            unsafe {
                b.truncate_bytes(len - 3);
                b.push_bytes(&joined);
                b.push_bytes(&addition[3..]);
            }
            return;
        }
        // SAFETY: on Unix-like platforms any bytes; on Windows, no surrogate
        // pair split at the junction
        unsafe { b.push_bytes(addition) }
    }
}

/// The `OsString` operations of the guard (see [`HipMut`]).
impl<'a, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, enc::OsStr, R> {
    /// Appends an OS string (see `OsString::push`).
    #[inline]
    pub fn push(&mut self, addition: impl AsRef<OsStr>) {
        ops::push(self, addition.as_ref());
    }

    /// Lowercases the ASCII letters in place (see
    /// `OsStr::make_ascii_lowercase`).
    #[inline]
    pub const fn make_ascii_lowercase(&mut self) {
        // SAFETY: ASCII bytes stand alone in the platform encoding
        unsafe { self.bytes_mut() }.make_ascii_lowercase();
    }

    /// Uppercases the ASCII letters in place (see
    /// `OsStr::make_ascii_uppercase`).
    #[inline]
    pub const fn make_ascii_uppercase(&mut self) {
        // SAFETY: ASCII bytes stand alone in the platform encoding
        unsafe { self.bytes_mut() }.make_ascii_uppercase();
    }
}
