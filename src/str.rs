//! UTF-8 strings: [`HipStr`], [`SmallStr`], [`TinyStr`].
//!
//! The API mirrors `String`, and every value dereferences to `str`, so
//! `str`'s methods (`chars`, `split`, `trim`, …) are available without a copy.
//! The three sizes hold the same values and differ by storage (see the
//! [three sizes](crate#three-sizes) table): `HipStr` is 3 words, keeps up to
//! 23 bytes inline on 64-bit platforms, borrows a `&str` and adopts a
//! `String` without copying; `SmallStr` is 2 words (15 bytes inline) and
//! borrows; `TinyStr` is 1 word (7 bytes inline) and never borrows.
//!
//! The aliases here are generic over the [backend](crate::backend): the crate
//! root's [`HipStr`][crate::HipStr] is the thread-safe `Arc` one,
//! [`LocalHipStr`] the `Rc` one.
//!
//! `mutate` returns a [`HipMut`] guard that edits the value in place, like a
//! `String`. [`Hip::convert`] and
//! [`Hip::try_convert`] move a value to another size,
//! backend or family, keeping the buffer when the target can hold it (see
//! [`convert`](crate::convert)). Values that never allocate are in
//! [`inline`](crate::inline), as [`InlineStr`](crate::InlineStr).
//!
//! The types of the splitting and editing methods ([`Pattern`],
//! [`DoubleEndedPattern`], [`Drain`], [`DrainMut`]) and the slicing errors
//! ([`SliceError`], [`SliceErrorKind`]) are re-exported here.
//!
//! # Examples
//!
//! ```
//! use hipstr::HipStr;
//!
//! // A `const` borrowed literal: no allocation, no copy.
//! const GREETING: HipStr = HipStr::borrowed("Hello, world!");
//! assert_eq!(GREETING, "Hello, world!");
//!
//! // A 3-word value adopts a `String` buffer, and a slice of it shares that
//! // buffer: `tail` starts 4 bytes into `text`, no copy.
//! let owned = String::from("the quick brown fox jumps over the lazy dog");
//! let text = HipStr::from(owned);
//! let tail = text.slice(4..);
//! assert_eq!(tail, "quick brown fox jumps over the lazy dog");
//! assert_eq!(tail.as_ptr(), text.as_ptr().wrapping_add(4));
//! ```
//!
#![doc = str_hip!()]
#![doc = str_small!()]
#![doc = str_tiny!()]
#![doc = hip_str!("crate::HipStr")]
#![doc = local_hip_str!()]
#![doc = pattern!()]
#![doc = double_ended_pattern!()]
#![doc = hip_convert!()]
#![doc = hip_try_convert!()]

use alloc::borrow::Cow;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::str::Utf8Error;

use super::enc::{Bytes, Str};
use super::family::{impl_borrowed_ctors, impl_std_glue};
use super::hip::Hip;
pub use crate::hip_mut::HipMut;
#[cfg(feature = "hip")]
pub use crate::pattern::IterWrapper;
pub use crate::pattern::{DoubleEndedPattern, Pattern, ReversePattern};
pub use crate::slice::{SliceError, SliceErrorKind};
pub use crate::string_ops::{Drain, DrainMut};

/// `serde` helpers.
#[cfg(feature = "serde")]
pub mod serde {
    pub use crate::serde_impl::string::borrow_deserialize;

    #[cfg(test)]
    mod tests;
}

#[cfg(all(feature = "borsh", test))]
mod borsh {
    use borsh::io::ErrorKind;
    use borsh::{BorshDeserialize, BorshSerialize};

    mod tests;
}

#[cfg(test)]
mod tests;

super::generic_aliases!(Str, HipStr, SmallStr, TinyStr, "string");

impl_std_glue!(Str, str, String);
impl_borrowed_ctors!(Str, str, |value| value.as_bytes());

#[cfg(feature = "std")]
impl<'a, R: crate::repr::ReprOps<'a>> AsRef<std::ffi::OsStr> for Hip<Str, R> {
    #[inline]
    fn as_ref(&self) -> &std::ffi::OsStr {
        std::ffi::OsStr::new(self.as_inner())
    }
}

#[cfg(feature = "std")]
impl<'a, R: crate::repr::ReprOps<'a>> AsRef<std::path::Path> for Hip<Str, R> {
    #[inline]
    fn as_ref(&self) -> &std::path::Path {
        std::path::Path::new(self.as_inner())
    }
}

#[cfg(feature = "std")]
impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<Str, R>> for std::ffi::OsString {
    /// O(1) when the value uniquely owns an adopted buffer.
    #[inline]
    fn from(value: Hip<Str, R>) -> Self {
        value.into_owned_std().into()
    }
}

#[cfg(feature = "std")]
impl<'a, R: crate::repr::ReprOps<'a>> std::net::ToSocketAddrs for Hip<Str, R> {
    type Iter = std::vec::IntoIter<std::net::SocketAddr>;

    #[inline]
    fn to_socket_addrs(&self) -> std::io::Result<Self::Iter> {
        self.as_inner().to_socket_addrs()
    }
}

super::hip::impl_const_typed_accessors!(Str, str, |b| core::str::from_utf8_unchecked(b), |v| v
    .as_bytes());

/// `const` string accessors and UTF-8 conversions, per representation.
macro_rules! impl_const_str {
    ($(#[$m:meta] [$($lt:lifetime)?] $repr:ty),* $(,)?) => {$(
        #[$m]
        impl<$($lt,)? B: super::backend::Backend> Hip<Str, $repr> {
            /// Extracts a string slice of the entire `HipStr`.
            ///
            /// # Examples
            ///
            /// Basic usage:
            ///
            /// ```
            /// # use hipstr::HipStr;
            /// let s = HipStr::from("foobar");
            ///
            /// assert_eq!("foobar", s.as_str());
            /// ```
            #[inline]
            #[must_use]
            pub const fn as_str(&self) -> &str {
                self.as_typed()
            }

            /// Returns a slice of [`u8`]s bytes that were attempted to convert to a `HipStr`.
            ///
            /// # Examples
            ///
            /// Basic usage:
            ///
            /// ```
            /// # use hipstr::{HipStr, HipBytes};
            /// // some invalid bytes, in a vector
            /// let bytes = HipBytes::from(vec![0, 159]);
            ///
            /// let value = HipStr::from_utf8(bytes);
            ///
            /// assert_eq!(&[0, 159], value.unwrap_err().as_bytes());
            /// ```
            #[inline]
            #[must_use]
            pub const fn as_bytes(&self) -> &[u8] {
                self.repr().as_slice()
            }

            /// Converts a `HipBytes` (a sequence of bytes) to a `HipStr`.
            ///
            /// Both `HipBytes` and `HipStr` are made of bytes, so this function
            /// converts between the two without copying any allocated data.
            /// However, not all byte sequences are valid strings: `HipStr` (like
            /// `std`'s [`String`]) requires that it is valid UTF-8. `from_utf8()`
            /// checks to ensure that the bytes are valid UTF-8, and then does the
            /// conversion.
            ///
            /// If you are sure that the byte slice is valid UTF-8, and you don't want
            /// to incur the overhead of the validity check, there is an unsafe version
            /// of this function, [`from_utf8_unchecked`], which has the same behavior
            /// but skips the check.
            ///
            /// The inverse of this method is [`into_bytes`].
            ///
            /// # Errors
            ///
            /// Returns [`Err`] if the slice is not UTF-8 with a description as to why the
            /// provided bytes are not UTF-8. The vector you moved in is also included.
            ///
            /// # Examples
            ///
            /// Basic usage:
            ///
            /// ```
            /// # use hipstr::{HipBytes, HipStr};
            /// // some bytes, in a vector
            /// let sparkle_heart = HipBytes::borrowed(&[240, 159, 146, 150]);
            ///
            /// // We know these bytes are valid, so we'll use `unwrap()`.
            /// let sparkle_heart = HipStr::from_utf8(sparkle_heart).unwrap();
            ///
            /// assert_eq!("💖", sparkle_heart);
            /// ```
            ///
            /// Incorrect bytes:
            ///
            /// ```
            /// # use hipstr::{HipBytes, HipStr};
            /// // some invalid bytes, in a vector
            /// let sparkle_heart = HipBytes::borrowed(&[0, 159, 146, 150]);
            ///
            /// assert!(HipStr::from_utf8(sparkle_heart).is_err());
            /// ```
            ///
            /// See the docs for [`FromUtf8Error`] for more details on what you can do
            /// with this error.
            ///
            /// [`from_utf8_unchecked`]: Self::from_utf8_unchecked
            /// [`into_bytes`]: Self::into_bytes
            #[cfg(feature = "bytes")]
            pub const fn from_utf8(bytes: Hip<Bytes, $repr>) -> Result<Self, FromUtf8Error<$repr>> {
                match core::str::from_utf8(bytes.repr().as_slice()) {
                    // SAFETY: checked
                    Ok(_) => Ok(unsafe { Self::from_utf8_unchecked(bytes) }),
                    Err(error) => Err(FromUtf8Error { bytes, error }),
                }
            }

            /// Converts a `HipBytes` to a `HipStr` without checking that the
            /// string contains valid UTF-8.
            ///
            /// See the safe version, [`from_utf8`](Self::from_utf8), for more details.
            ///
            /// # Safety
            ///
            /// This function is unsafe because it does not check that the bytes passed
            /// to it are valid UTF-8. If this constraint is violated, it may cause
            /// memory unsafety issues with future users of the `HipStr`, as the rest of
            /// the library assumes that `HipStr`s are valid UTF-8.
            ///
            /// # Examples
            ///
            /// Basic usage:
            ///
            /// ```
            /// # use hipstr::{HipBytes, HipStr};
            /// // the bytes are known to be valid UTF-8
            /// let sparkle_heart = HipBytes::borrowed(&[240, 159, 146, 150]);
            ///
            /// // SAFETY: the bytes are valid UTF-8
            /// let sparkle_heart = unsafe { HipStr::from_utf8_unchecked(sparkle_heart) };
            ///
            /// assert_eq!("💖", sparkle_heart);
            /// ```
            #[cfg(feature = "bytes")]
            #[inline]
            #[must_use]
            pub const unsafe fn from_utf8_unchecked(bytes: Hip<Bytes, $repr>) -> Self {
                // SAFETY: precondition
                unsafe { Self::from_repr(bytes.into_repr()) }
            }
        }
    )*};
}

crate::repr::for_each_repr!(impl_const_str);

impl<'a, R: crate::repr::ReprOps<'a>> Hip<Str, R> {
    /// Converts a `HipStr` into a `HipBytes`.
    ///
    /// It consumes the `HipStr` without copying the content.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("hello");
    /// let b = s.into_bytes();
    ///
    /// assert_eq!(&[104, 101, 108, 108, 111][..], &b[..]);
    /// ```
    #[cfg(feature = "bytes")]
    #[inline]
    #[must_use]
    pub const fn into_bytes(self) -> Hip<Bytes, R> {
        // SAFETY: no invariant on bytes
        unsafe { Hip::from_repr(self.into_repr()) }
    }

    /// Converts into a `String`, in O(1) when the value uniquely owns an
    /// adopted buffer, by copying otherwise.
    #[inline]
    #[must_use]
    pub fn into_string(self) -> String {
        self.into_owned_std()
    }

    /// Extracts a mutable string slice of the entire `HipStr` if possible.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("foo");
    /// let slice = s.as_mut_str().unwrap();
    /// slice.make_ascii_uppercase();
    /// assert_eq!("FOO", slice);
    /// ```
    #[inline]
    pub fn as_mut_str(&mut self) -> Option<&mut str> {
        if self.repr().is_unique() {
            Some(self.to_mut_str())
        } else {
            None
        }
    }

    #[inline]
    #[allow(
        clippy::wrong_self_convention,
        reason = "same name as on the current types"
    )]
    /// Extracts a mutable string slice of the entire `HipStr` changing the
    /// representation (and thus _potentially reallocating_) if the current
    /// representation cannot be mutated.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::borrowed("foo");
    /// let slice = s.to_mut_str();
    /// slice.make_ascii_uppercase();
    /// assert_eq!("FOO", slice);
    /// ```
    pub fn to_mut_str(&mut self) -> &mut str {
        // SAFETY: `str`'s safe API preserves UTF-8
        let bytes = unsafe { self.repr_mut() }.to_mut_slice();
        // SAFETY: type invariant
        unsafe { core::str::from_utf8_unchecked_mut(bytes) }
    }

    /// Appends a given string slice onto the end of this `HipStr`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("cork");
    /// s.push_str("screw");
    /// assert_eq!(s, "corkscrew");
    /// ```
    #[inline]
    pub fn push_str(&mut self, addition: &str) {
        // SAFETY: concatenation of UTF-8 is UTF-8
        unsafe { self.push_bytes(addition.as_bytes()) }
    }

    /// Appends the given [`char`] to the end of this `HipStr`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("abc");
    ///
    /// s.push('1');
    /// s.push('2');
    /// s.push('3');
    ///
    /// assert_eq!(s, "abc123");
    /// ```
    #[inline]
    pub fn push(&mut self, ch: char) {
        if ch.is_ascii() {
            // the representation's fused fast path (inline, or unique with
            // room): one dispatch, no `push_str` round trip
            // SAFETY: an ASCII byte is a whole character
            unsafe { self.repr_mut().push(ch as u8) };
        } else {
            self.push_str(ch.encode_utf8(&mut [0; 4]));
        }
    }

    /// Removes the last character from the string and returns it.
    ///
    /// Returns `None` if the string is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("abc");
    /// assert_eq!(s.pop(), Some('c'));
    /// assert_eq!(s, "ab");
    /// ```
    pub fn pop(&mut self) -> Option<char> {
        let ch = self.as_inner().chars().next_back()?;
        // SAFETY: cut at a character boundary
        unsafe { self.truncate_bytes(self.bytes().len() - ch.len_utf8()) };
        Some(ch)
    }

    /// Shortens this string to the specified length.
    ///
    /// If `new_len` is greater than the string's current length, this has no
    /// effect.
    ///
    /// # Panics
    ///
    /// Panics if `new_len` is not a char boundary.
    ///
    /// # Examples
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("abc");
    /// s.truncate(1);
    /// assert_eq!(s, "a");
    /// ```
    pub fn truncate(&mut self, new_len: usize) {
        if new_len < self.bytes().len() {
            assert!(
                self.as_inner().is_char_boundary(new_len),
                "new length is not a char boundary"
            );
            // SAFETY: cut at a character boundary
            unsafe { self.truncate_bytes(new_len) };
        }
    }

    /// Converts a `HipBytes` to a `HipStr`, including invalid characters.
    ///
    /// Strings are made of bytes ([`u8`]). However, not all byte sequences are
    /// valid strings: strings are required to be valid UTF-8. During this
    /// conversion, `from_utf8_lossy()` will replace any invalid UTF-8 sequences
    /// with [`U+FFFD REPLACEMENT CHARACTER`][U+FFFD], which looks like this: �
    ///
    /// [U+FFFD]: core::char::REPLACEMENT_CHARACTER
    ///
    /// If you are sure that the byte slice is valid UTF-8, and you don't want
    /// to incur the overhead of the conversion, there is an unsafe version
    /// of this function, [`from_utf8_unchecked`], which has the same behavior
    /// but skips the checks.
    ///
    #[doc = str_from_utf8_unchecked!()]
    ///
    /// If our byte sequence is invalid UTF-8, then we need to insert the
    /// replacement characters, which will change the size of the string, and
    /// hence, require to allocate a new string. But if it's already valid
    /// UTF-8, we don't need a new allocation and the output reuses the
    /// allocated data of the source.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::{HipBytes, HipStr};
    /// // some bytes, in a vector
    /// let sparkle_heart = HipBytes::from(vec![240, 159, 146, 150]);
    ///
    /// let sparkle_heart = HipStr::from_utf8_lossy(sparkle_heart);
    ///
    /// assert_eq!("💖", sparkle_heart);
    /// ```
    ///
    /// Incorrect bytes:
    ///
    /// ```
    /// # use hipstr::{HipBytes, HipStr};
    /// // some invalid bytes
    /// let input = HipBytes::borrowed(b"Hello \xF0\x90\x80World");
    /// let output = HipStr::from_utf8_lossy(input);
    ///
    /// assert_eq!("Hello �World", output);
    /// ```
    #[cfg(feature = "bytes")]
    #[must_use]
    pub fn from_utf8_lossy(bytes: Hip<Bytes, R>) -> Self {
        match String::from_utf8_lossy(bytes.as_inner()) {
            // SAFETY: valid UTF-8, as `Borrowed` is only returned when valid
            Cow::Borrowed(_) => unsafe { Self::from_repr(bytes.into_repr()) },
            Cow::Owned(s) => Self::from(s),
        }
    }

    /// Decodes a UTF-16–encoded vector `v` into a `HipStr`.
    ///
    /// # Errors
    ///
    /// Returns an [`FromUtf16Error`] if `v` contains any invalid data.
    ///
    /// [`FromUtf16Error`]: alloc::string::FromUtf16Error
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// // 𝄞music
    /// let v = &[0xD834, 0xDD1E, 0x006d, 0x0075,
    ///           0x0073, 0x0069, 0x0063];
    /// assert_eq!(HipStr::from("𝄞music"),
    ///            HipStr::from_utf16(v).unwrap());
    ///
    /// // 𝄞mu<invalid>ic
    /// let v = &[0xD834, 0xDD1E, 0x006d, 0x0075,
    ///           0xD800, 0x0069, 0x0063];
    /// assert!(HipStr::from_utf16(v).is_err());
    /// ```
    pub fn from_utf16(v: &[u16]) -> Result<Self, alloc::string::FromUtf16Error> {
        // std builds the error
        Self::decode_utf16(v.iter().copied(), v.len(), false, false)
            .map_or_else(|| String::from_utf16(v).map(Self::from), Ok)
    }

    /// Decodes a UTF-16–encoded slice `v` into a `HipStr`, replacing
    /// invalid data with [the replacement character (`U+FFFD`)][U+FFFD].
    ///
    /// [U+FFFD]: core::char::REPLACEMENT_CHARACTER
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// // 𝄞mus<invalid>ic<invalid>
    /// let v = &[0xD834, 0xDD1E, 0x006d, 0x0075,
    ///           0x0073, 0xDD1E, 0x0069, 0x0063,
    ///           0xD834];
    ///
    /// assert_eq!("𝄞mus\u{FFFD}ic\u{FFFD}",
    ///            HipStr::from_utf16_lossy(v));
    /// ```
    #[must_use]
    pub fn from_utf16_lossy(v: &[u16]) -> Self {
        Self::decode_utf16(v.iter().copied(), v.len(), false, true).unwrap_or_default()
    }

    /// Creates a new `HipStr` by repeating this one `n` times.
    ///
    /// # Panics
    ///
    /// This function will panic if the capacity would overflow.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// assert_eq!(HipStr::from("abc").repeat(4), HipStr::from("abcabcabcabc"));
    /// ```
    ///
    /// A panic upon overflow:
    ///
    /// ```should_panic
    /// # use hipstr::HipStr;
    /// // this will panic at runtime
    /// let huge = HipStr::from("0123456789abcdef").repeat(usize::MAX);
    /// ```
    #[must_use]
    pub fn repeat(&self, n: usize) -> Self {
        match n {
            0 => return Self::default(),
            1 => return self.clone(),
            _ => {}
        }
        if self.is_empty() {
            return Self::default();
        }
        let len = self
            .bytes()
            .len()
            .checked_mul(n)
            .expect("capacity overflow");
        let mut result = Self::with_capacity(len);
        for _ in 0..n {
            result.push_str(self.as_inner());
        }
        result
    }

    /// Returns a copy of this string where each character is mapped to its
    /// ASCII lower case equivalent.
    ///
    /// ASCII letters 'A' to 'Z' are mapped to 'a' to 'z',
    /// but non-ASCII letters are unchanged.
    ///
    /// To lowercase the value in-place, use [`make_ascii_lowercase`].
    ///
    /// To lowercase ASCII characters in addition to non-ASCII characters, use
    /// [`to_lowercase`].
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("Grüße, Jürgen ❤");
    ///
    /// assert_eq!("grüße, jürgen ❤", s.to_ascii_lowercase());
    /// ```
    ///
    /// [`make_ascii_lowercase`]: Self::make_ascii_lowercase
    /// [`to_lowercase`]: Self::to_lowercase
    #[must_use]
    pub fn to_ascii_lowercase(&self) -> Self {
        let mut result = self.clone();
        result.make_ascii_lowercase();
        result
    }

    /// Returns a copy of this string where each character is mapped to its
    /// ASCII upper case equivalent.
    ///
    /// ASCII letters 'a' to 'z' are mapped to 'A' to 'Z',
    /// but non-ASCII letters are unchanged.
    ///
    /// To uppercase the value in-place, use [`make_ascii_uppercase`].
    ///
    /// To uppercase ASCII characters in addition to non-ASCII characters, use
    /// [`to_uppercase`].
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("Grüße, Jürgen ❤");
    ///
    /// assert_eq!("GRüßE, JüRGEN ❤", s.to_ascii_uppercase());
    /// ```
    ///
    /// [`make_ascii_uppercase`]: Self::make_ascii_uppercase
    /// [`to_uppercase`]: Self::to_uppercase
    #[must_use]
    pub fn to_ascii_uppercase(&self) -> Self {
        let mut result = self.clone();
        result.make_ascii_uppercase();
        result
    }

    /// Converts this string to its ASCII lower case equivalent in-place.
    ///
    /// ASCII letters 'A' to 'Z' are mapped to 'a' to 'z',
    /// but non-ASCII letters are unchanged.
    ///
    /// To return a new lowercased value without modifying the existing one, use
    /// [`to_ascii_lowercase`].
    ///
    /// [`to_ascii_lowercase`]: Self::to_ascii_lowercase
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("GRÜßE, JÜRGEN ❤");
    ///
    /// s.make_ascii_lowercase();
    ///
    /// assert_eq!("grÜße, jÜrgen ❤", s);
    /// ```
    pub fn make_ascii_lowercase(&mut self) {
        if self.as_inner().bytes().any(|b| b.is_ascii_uppercase()) {
            self.to_mut_str().make_ascii_lowercase();
        }
    }

    /// Converts this string to its ASCII upper case equivalent in-place.
    ///
    /// ASCII letters 'a' to 'z' are mapped to 'A' to 'Z',
    /// but non-ASCII letters are unchanged.
    ///
    /// To return a new uppercased value without modifying the existing one, use
    /// [`to_ascii_uppercase`].
    ///
    /// [`to_ascii_uppercase`]: Self::to_ascii_uppercase
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let mut s = HipStr::from("Grüße, Jürgen ❤");
    ///
    /// s.make_ascii_uppercase();
    ///
    /// assert_eq!("GRüßE, JüRGEN ❤", s);
    /// ```
    pub fn make_ascii_uppercase(&mut self) {
        if self.as_inner().bytes().any(|b| b.is_ascii_lowercase()) {
            self.to_mut_str().make_ascii_uppercase();
        }
    }

    /// Returns the lowercase equivalent of this string, as a new `HipStr`.
    ///
    /// 'Lowercase' is defined according to the terms of the Unicode Derived Core Property
    /// `Lowercase`.
    ///
    /// Since some characters can expand into multiple characters when changing
    /// the case, this function returns a new value instead of modifying the
    /// parameter in-place.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("HELLO");
    ///
    /// assert_eq!("hello", s.to_lowercase());
    /// ```
    ///
    /// A tricky example, with sigma:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let sigma = HipStr::from("Σ");
    ///
    /// assert_eq!("σ", sigma.to_lowercase());
    ///
    /// // but at the end of a word, it's ς, not σ:
    /// let odysseus = HipStr::from("ὈΔΥΣΣΕΎΣ");
    ///
    /// assert_eq!("ὀδυσσεύς", odysseus.to_lowercase());
    /// ```
    ///
    /// Languages without case are not changed:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let new_year = HipStr::from("农历新年");
    ///
    /// assert_eq!(new_year, new_year.to_lowercase());
    /// ```
    #[must_use]
    pub fn to_lowercase(&self) -> Self {
        let s = self.as_inner();
        if s.is_ascii() {
            // copied once, then mapped in place
            let mut out = Self::from_inner(s);
            // unique: in place, no copy
            out.to_mut_str().make_ascii_lowercase();
            return out;
        }
        // std's loop is the fastest for the rest (and only it knows the
        // final sigma rule)
        Self::from(s.to_lowercase())
    }

    /// Returns a new string with every non-overlapping match of a pattern
    /// replaced by another string.
    ///
    /// Works like [`str::replace`], but returns a `HipStr` rather than a
    /// `String` -- for every size, since the result is a new value rather than
    /// a slice of this one.
    ///
    /// See [`str::replace`] for examples and possible patterns.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("this is old");
    /// assert_eq!(s.replace("old", "new"), "this is new");
    /// ```
    #[must_use]
    pub fn replace<P: Pattern>(&self, from: P, to: &str) -> Self {
        self.replacen(from, to, usize::MAX)
    }

    /// Returns a new string with the first `count` non-overlapping matches of a
    /// pattern replaced by another string.
    ///
    /// Works like [`str::replacen`], but returns a `HipStr` rather than a
    /// `String`.
    ///
    /// See [`str::replacen`] for examples and possible patterns.
    ///
    /// With `count == 0` the value is cloned instead of copied into a new
    /// buffer: std returns a fresh `String` there, while this keeps the
    /// representation (and may keep sharing the buffer). The value is the same;
    /// only the repr-inspection API can tell.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("this is old");
    /// assert_eq!(s.replacen("is", "was", 1), "thwas is old");
    /// ```
    #[must_use]
    pub fn replacen<P: Pattern>(&self, from: P, to: &str, count: usize) -> Self {
        if count == 0 {
            return self.clone();
        }
        let haystack: &str = self.as_inner();
        // the matches are `str`'s own (non-overlapping, left to right), so the
        // gaps and the replacements are copied once each
        Self::build(haystack.len(), |out| {
            let mut last = 0;
            for (at, matched) in from.match_indices(haystack).take(count) {
                out.push_str(&haystack[last..at]);
                out.push_str(to);
                last = at + matched.len();
            }
            out.push_str(&haystack[last..]);
        })
        .0
    }

    /// Returns the uppercase equivalent of this string, as a new `HipStr`.
    ///
    /// 'Uppercase' is defined according to the terms of the Unicode Derived Core Property
    /// `Uppercase`.
    ///
    /// Since some characters can expand into multiple characters when changing
    /// the case, this function returns a new value instead of modifying the
    /// parameter in-place.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("hello");
    ///
    /// assert_eq!("HELLO", s.to_uppercase());
    /// ```
    ///
    /// Scripts without case are not changed:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let new_year = HipStr::from("农历新年");
    ///
    /// assert_eq!(new_year, new_year.to_uppercase());
    /// ```
    ///
    /// One character can become multiple:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let s = HipStr::from("tschüß");
    ///
    /// assert_eq!("TSCHÜSS", s.to_uppercase());
    /// ```
    #[must_use]
    pub fn to_uppercase(&self) -> Self {
        let s = self.as_inner();
        if s.is_ascii() {
            // copied once, then mapped in place
            let mut out = Self::from_inner(s);
            // unique: in place, no copy
            out.to_mut_str().make_ascii_uppercase();
            return out;
        }
        // std's loop is the fastest for the rest
        Self::from(s.to_uppercase())
    }

    /// Concatenates some string slices into a single `HipStr`.
    ///
    /// The related constructor [`concat`](Self::concat) is more general but may be
    /// less efficient due to the absence of specialization in Rust.
    ///
    /// # Examples
    ///
    /// ```rust
    /// # use hipstr::HipStr;
    /// let c = HipStr::concat_slices(&["hello", " world", "!"]);
    /// assert_eq!(c, "hello world!");
    /// ```
    #[must_use]
    pub fn concat_slices(slices: &[&str]) -> Self {
        Self::concat(slices)
    }

    /// Concatenates string slices (or things than can be seen as string slices)
    /// together into a new `HipStr`.
    ///
    /// # Panics
    ///
    /// During the concatenation, the iterator is ran twice: once to get the
    /// expected new length, and again to do the actual copy.
    /// If the returned slices are not the same and the new length is greater
    /// than the expected length, the function panics (before actually
    /// overflowing).
    ///
    /// This behavior differs from [`Concat`](alloc::slice::Concat) that reallocates when
    /// needed.
    ///
    /// # Examples
    ///
    /// ```rust
    /// # use hipstr::HipStr;
    /// let c  = HipStr::concat(&["hello", " world", "!"]);
    /// assert_eq!(c, "hello world!");
    ///
    /// let c2 = HipStr::concat(["hello".to_string(), " world".to_string(), "!".to_string()]);
    /// assert_eq!(c2, "hello world!");
    ///
    /// let c3 = HipStr::concat(vec!["hello", " world", "!"].iter());
    /// assert_eq!(c3, "hello world!");
    /// ```
    #[must_use]
    pub fn concat<S: AsRef<str>, I: IntoIterator<Item = S>>(slices: I) -> Self
    where
        I::IntoIter: Clone,
    {
        let iter = slices.into_iter();
        let len = iter
            .clone()
            .map(|s| s.as_ref().len())
            .try_fold(0usize, usize::checked_add)
            .expect("capacity overflow");
        let mut result = Self::with_capacity(len);
        for s in iter {
            result.push_str(s.as_ref());
        }
        assert_eq!(result.bytes().len(), len, "inconsistent iterator");
        result
    }

    /// Joins some string slices with the given separator string slice into a
    /// new `HipStr`, that is, concatenates the strings inserting the
    /// separator between each pair of adjacent strings.
    ///
    /// The related constructor [`join`](Self::join) is more general but may be less
    /// efficient due to the absence of specialization in Rust.
    ///
    /// # Examples
    ///
    /// ```rust
    /// # use hipstr::HipStr;
    /// let s = HipStr::join_slices(&["hello", "world", "rust"], ", ");
    /// assert_eq!(s, "hello, world, rust");
    /// ```
    #[must_use]
    pub fn join_slices(slices: &[&str], sep: &str) -> Self {
        Self::join(slices, sep)
    }

    /// Joins strings together with the given separator string into a new `HipStr`,
    /// that is, concatenates the strings inserting the separator between each pair of
    /// adjacent strings.
    ///
    /// # Panics
    ///
    /// During the concatenation the iterator is ran twice: once to get the
    /// expected new length, and again to do the actual copy.
    /// If the returned strings are not the same and the new length is greater
    /// than the expected length, the function panics (before actually
    /// overflowing).
    ///
    /// This behavior differs from [`Join`](alloc::slice::Join) that reallocates if needed.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipStr;
    /// let slices = &["hello", "world", "rust"];
    /// let sep = ", ";
    /// let joined = HipStr::join(slices, sep);
    /// assert_eq!(joined, "hello, world, rust");
    ///
    /// let joined = HipStr::join(["hello".to_string(), "world".to_string(), "rust".to_string()].iter(), sep.to_string());
    /// assert_eq!(joined, "hello, world, rust");
    ///
    /// let joined = HipStr::join(slices.to_vec().iter(), sep);
    /// assert_eq!(joined, "hello, world, rust");
    /// ```
    #[must_use]
    pub fn join<S: AsRef<str>, I: IntoIterator<Item = S>>(slices: I, sep: impl AsRef<str>) -> Self
    where
        I::IntoIter: Clone,
    {
        let sep = sep.as_ref();
        let iter = slices.into_iter();
        let (count, len) = iter
            .clone()
            .try_fold((0usize, 0usize), |(c, l), s| {
                Some((c.checked_add(1)?, l.checked_add(s.as_ref().len())?))
            })
            .expect("capacity overflow");
        let expected = sep
            .len()
            .checked_mul(count.saturating_sub(1))
            .and_then(|seps| len.checked_add(seps))
            .expect("capacity overflow");
        let mut result = Self::with_capacity(expected);
        for (i, s) in iter.enumerate() {
            if i > 0 {
                result.push_str(sep);
            }
            result.push_str(s.as_ref());
        }
        assert_eq!(result.bytes().len(), expected, "inconsistent iterator");
        result
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> fmt::Display for Hip<Str, R> {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_inner().fmt(f)
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> fmt::Write for Hip<Str, R> {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
        Ok(())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> AsRef<[u8]> for Hip<Str, R> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.bytes()
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<char> for Hip<Str, R> {
    #[inline]
    fn from(ch: char) -> Self {
        Self::from_inner(ch.encode_utf8(&mut [0; 4]))
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<Vec<u8>> for Hip<Str, R> {
    type Error = alloc::string::FromUtf8Error;

    #[inline]
    fn try_from(bytes: Vec<u8>) -> Result<Self, Self::Error> {
        String::from_utf8(bytes).map(Self::from)
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<&[u8]> for Hip<Str, R> {
    type Error = Utf8Error;

    #[inline]
    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        core::str::from_utf8(bytes).map(Self::from_inner)
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<Str, R>> for alloc::boxed::Box<[u8]> {
    /// The bytes, reusing the buffer when the bytes family is enabled (see
    /// `str::into_boxed_bytes`).
    #[inline]
    fn from(value: Hip<Str, R>) -> Self {
        #[cfg(feature = "bytes")]
        {
            value.into_bytes().into_vec().into_boxed_slice()
        }
        #[cfg(not(feature = "bytes"))]
        {
            value.as_inner().as_bytes().to_vec().into_boxed_slice()
        }
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<Hip<Bytes, R>> for String {
    type Error = Utf8Error;

    /// Checks the bytes are UTF-8, then reuses the buffer (see
    /// `TryFrom<Vec<u8>> for String`; the hipstr-to-hipstr form is
    /// `TryFrom<HipBytes> for HipStr`).
    #[inline]
    fn try_from(value: Hip<Bytes, R>) -> Result<Self, Self::Error> {
        // checked before taking the vector, which may copy
        core::str::from_utf8(value.as_inner())?;
        // SAFETY: just checked
        Ok(unsafe { Self::from_utf8_unchecked(value.into_vec()) })
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<Str, R>> for Vec<u8> {
    /// O(1) when the value uniquely owns an adopted buffer.
    #[inline]
    fn from(s: Hip<Str, R>) -> Self {
        s.into_owned_std().into_bytes()
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> core::str::FromStr for Hip<Str, R> {
    type Err = core::convert::Infallible;

    #[inline]
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Self::from_inner(s))
    }
}

impl<'a, 'b, R: crate::repr::ReprOps<'a>> Extend<&'b str> for Hip<Str, R> {
    fn extend<I: IntoIterator<Item = &'b str>>(&mut self, iter: I) {
        for s in iter {
            self.push_str(s);
        }
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> Extend<char> for Hip<Str, R> {
    fn extend<I: IntoIterator<Item = char>>(&mut self, iter: I) {
        let iter = iter.into_iter();
        // SAFETY: reserving does not change the content
        unsafe { self.repr_mut() }.reserve(iter.size_hint().0);
        for ch in iter {
            self.push(ch);
        }
    }
}

impl<'a, 'b, R: crate::repr::ReprOps<'a>> FromIterator<&'b str> for Hip<Str, R> {
    fn from_iter<I: IntoIterator<Item = &'b str>>(iter: I) -> Self {
        let mut result = Self::default();
        result.extend(iter);
        result
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> FromIterator<char> for Hip<Str, R> {
    fn from_iter<I: IntoIterator<Item = char>>(iter: I) -> Self {
        let mut result = Self::default();
        result.extend(iter);
        result
    }
}

#[cfg(feature = "bytes")]
#[cfg_attr(
    any(feature = "hip", feature = "small", feature = "tiny"),
    doc = "Error of [`Hip::<Str, _>::from_utf8`], giving the bytes back.\n\
           \n\
           The conversion APIs use other error shapes: [`Hip::try_convert`]\n\
           and `TryFrom<HipBytes>` return `ConvertError<HipBytes, Utf8Error>`, while\n\
           `TryFrom<Vec<u8>>` uses std's `FromUtf8Error`."
)]
#[cfg_attr(
    not(any(feature = "hip", feature = "small", feature = "tiny")),
    doc = "Error of `Hip::<Str, _>::from_utf8`, giving the bytes back.\n\
           \n\
           The conversion APIs use other error shapes: `Hip::try_convert`\n\
           and `TryFrom<HipBytes>` return `ConvertError<HipBytes, Utf8Error>`, while\n\
           `TryFrom<Vec<u8>>` uses std's `FromUtf8Error`."
)]
pub struct FromUtf8Error<R> {
    bytes: Hip<Bytes, R>,
    error: Utf8Error,
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> FromUtf8Error<R> {
    /// Returns a slice of [`u8`]s bytes that were attempted to convert to a `HipStr`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::{HipStr, HipBytes};
    /// // some invalid bytes, in a vector
    /// let bytes = HipBytes::from(vec![0, 159]);
    ///
    /// let value = HipStr::from_utf8(bytes);
    ///
    /// assert_eq!(&[0, 159], value.unwrap_err().as_bytes());
    /// ```
    #[inline]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_inner()
    }

    /// Gives the rejected bytes back, without copying them.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::{HipBytes, HipStr};
    /// let bytes = HipBytes::from(vec![0, 159]);
    /// let error = HipStr::from_utf8(bytes).unwrap_err();
    ///
    /// assert_eq!(&[0, 159][..], &error.into_bytes()[..]);
    /// ```
    #[inline]
    #[must_use]
    pub fn into_bytes(self) -> Hip<Bytes, R> {
        self.bytes
    }

    /// Fetch a `Utf8Error` to get more details about the conversion failure.
    ///
    /// The [`Utf8Error`] type provided by [`std::str`] represents an error that may
    /// occur when converting a slice of [`u8`]s to a [`&str`]. In this sense, it's
    /// an analogue to `FromUtf8Error`. See its documentation for more details
    /// on using it.
    ///
    /// [`std::str`]: core::str "std::str"
    /// [`&str`]: prim@str "&str"
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::{HipStr, HipBytes};
    /// // some invalid bytes, in a vector
    /// let bytes = HipBytes::from(vec![0, 159]);
    ///
    /// let error = HipStr::from_utf8(bytes).unwrap_err().utf8_error();
    ///
    /// // the first byte is invalid here
    /// assert_eq!(1, error.valid_up_to());
    /// ```
    #[inline]
    #[must_use]
    pub const fn utf8_error(&self) -> Utf8Error {
        self.error
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> fmt::Debug for FromUtf8Error<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FromUtf8Error")
            .field("bytes", &self.bytes)
            .field("error", &self.error)
            .finish()
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> Clone for FromUtf8Error<R> {
    fn clone(&self) -> Self {
        Self {
            bytes: self.bytes.clone(),
            error: self.error,
        }
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> PartialEq for FromUtf8Error<R> {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes && self.error == other.error
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> Eq for FromUtf8Error<R> {}

#[cfg(feature = "bytes")]
impl<R> fmt::Display for FromUtf8Error<R> {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> core::error::Error for FromUtf8Error<R> {}
