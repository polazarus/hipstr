//! `bstr` byte strings: [`HipBStr`], [`SmallBStr`], [`TinyBStr`].
//!
//! Requires the `bstr` feature. These types dereference to [`BStr`], so they
//! get `bstr`'s string-like API (`find`, `lines`, `to_str_lossy`, …) and its
//! `Debug`/`Display`, which show the bytes as text. Conversions with the other
//! byte families ([`HipBytes`], [`HipStr`], …)
//! keep the storage.
//!
//! # Examples
//!
//! ```
//! use bstr::ByteSlice;
//! use hipstr::HipBStr;
//!
//! const GREETING: HipBStr = HipBStr::from_static(b"Hello, \xF0\x9F\xA6\x80!");
//! assert_eq!(GREETING.find("!"), Some(11));
//! assert_eq!(format!("{GREETING}"), "Hello, 🦀!");
//! ```
//!
#![doc = bstr_hip!()]
#![doc = bstr_small!()]
#![doc = bstr_tiny!()]
#![doc = hip_bytes!()]
#![doc = hip_str!()]

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use ::bstr::{BStr, BString};

use super::enc::{self, Bytes, Str};
use super::family::impl_std_glue;
use super::hip::Hip;
pub use crate::hip_mut::HipMut;
pub use crate::slice::{SliceError, SliceErrorKind};
pub use crate::std_traits::IntoIter;
pub use crate::vec_ops::{ByteVec, Drain, DrainMut, ExtractIf, ExtractIfMut, Splice, SpliceMut};

super::generic_aliases!(
    enc::BStr,
    HipBStr,
    SmallBStr,
    TinyBStr,
    "`bstr` byte string"
);

/// `&[u8]` to `&BStr`, in a `const` context.
///
/// `bstr` guarantees that `&BStr` has the same representation as `&[u8]`
/// (`BStr` is `#[repr(transparent)]` over `[u8]`), so this is a cast.
pub(crate) const fn bstr_from_bytes(bytes: &[u8]) -> &BStr {
    // SAFETY: same representation (documented by `bstr`)
    unsafe { &*(core::ptr::from_ref(bytes) as *const BStr) }
}

/// `&BStr` to `&[u8]`, in a `const` context.
const fn bytes_from_bstr(bstr: &BStr) -> &[u8] {
    // SAFETY: same representation (documented by `bstr`)
    unsafe { &*(core::ptr::from_ref(bstr) as *const [u8]) }
}

// `BString` has no `From<Box<BStr>>`
impl_std_glue!(enc::BStr, BStr, BString, no_box);
super::hip::impl_const_typed_accessors!(enc::BStr, BStr, |b| bstr_from_bytes(b), |v| {
    bytes_from_bstr(v)
});

/// `const` accessors and constructors, per representation.
macro_rules! impl_const_bstr {
    ($(#[$m:meta] [$($lt:lifetime)?] $repr:ty),* $(,)?) => {$(
        #[$m]
        impl<$($lt,)? B: super::backend::Backend> Hip<enc::BStr, $repr> {
            /// The `BStr` slice.
            #[inline]
            #[must_use]
            pub const fn as_bstr(&self) -> &BStr {
                self.as_typed()
            }

            /// The bytes.
            #[inline]
            #[must_use]
            pub const fn as_bytes(&self) -> &[u8] {
                self.repr().as_slice()
            }

            /// The bytes (same as [`as_bytes`](Self::as_bytes), as on `Vec`).
            #[inline]
            #[must_use]
            pub const fn as_slice(&self) -> &[u8] {
                self.repr().as_slice()
            }
        }
    )*};
}

crate::repr::for_each_repr!(impl_const_bstr);

/// `const` borrowing constructors for `BStr` and plain byte slices, for the
/// borrowing representations.
macro_rules! impl_borrowed_bstr {
    ($($feat:literal $repr:ident),*) => {$(
        #[cfg(feature = $feat)]
        impl<'a, B: super::backend::Backend> Hip<enc::BStr, super::repr::$repr<'a, B>> {
            /// Borrows a byte string without copying, in a `const` context too.
            ///
            /// # Panics
            ///
            /// On 32-bit targets, panics if the slice exceeds the
            /// representation's borrowed-length limit (1 GiB on `SmallBStr`).
            #[inline]
            #[must_use]
            pub const fn borrowed(value: &'a BStr) -> Self {
                Self::from_repr_const(super::repr::$repr::borrowed(bytes_from_bstr(value)))
            }

            /// Borrows a `'static` byte slice without copying, in a `const`
            /// context too.
            ///
            /// This is the `const` shorthand for byte-string literals
            /// (`b"..."`). For a `BStr` slice use [`borrowed`](Self::borrowed).
            #[inline]
            #[must_use]
            pub const fn from_static(bytes: &'static [u8]) -> Self {
                Self::from_repr_const(super::repr::$repr::borrowed(bytes))
            }

            /// Borrows bytes without copying, in a `const` context too.
            #[inline]
            #[must_use]
            pub const fn borrowed_bytes(bytes: &'a [u8]) -> Self {
                Self::from_repr_const(super::repr::$repr::borrowed(bytes))
            }
        }
    )*};
}

impl_borrowed_bstr!("hip" Wide, "small" Small);

impl<'a, R: crate::repr::ReprOps<'a>> Hip<enc::BStr, R> {
    /// Adopts a byte vector (inline if it fits).
    #[cfg(feature = "borsh")]
    #[inline]
    pub(crate) fn from_owned_bytes(bytes: Vec<u8>) -> Self {
        Self::from_owned(BString::new(bytes))
    }

    /// Converts into a `BString`, in O(1) when the value uniquely owns an
    /// adopted buffer, by copying otherwise.
    #[inline]
    #[must_use]
    pub fn into_bstring(self) -> BString {
        self.into_owned_std()
    }

    /// Converts into bytes, keeping the representation (no copy).
    #[cfg(feature = "bytes")]
    #[inline]
    #[must_use]
    pub const fn into_bytes(self) -> Hip<Bytes, R> {
        // SAFETY: no invariant on bytes
        unsafe { Hip::from_repr(self.into_repr()) }
    }

    /// Converts into a UTF-8 string, keeping the representation (no copy).
    ///
    /// # Errors
    ///
    /// Returns a [`ConvertError`](crate::ConvertError) with the original byte
    /// string (`into_source`) and a [`Utf8Error`](core::str::Utf8Error)
    /// (`reason`) if the bytes are not valid UTF-8.
    #[cfg(feature = "str")]
    pub fn into_str(
        self,
    ) -> Result<Hip<Str, R>, crate::convert::ConvertError<Self, core::str::Utf8Error>> {
        if let Err(reason) = core::str::from_utf8(self.bytes()) {
            return Err(crate::convert::ConvertError::new(self, reason));
        }
        // SAFETY: checked UTF-8
        Ok(unsafe { Hip::from_repr(self.into_repr()) })
    }

    /// Mutable access without copying, if inline or uniquely owned.
    #[inline]
    pub fn as_mut_bytes(&mut self) -> Option<&mut [u8]> {
        if self.repr().is_unique() {
            Some(self.to_mut_bytes())
        } else {
            None
        }
    }

    /// Mutable access, copying first if borrowed or shared.
    #[inline]
    #[allow(
        clippy::wrong_self_convention,
        reason = "same name pattern as the other families"
    )]
    pub fn to_mut_bytes(&mut self) -> &mut [u8] {
        // SAFETY: no invariant on bytes
        unsafe { self.repr_mut() }.to_mut_slice()
    }

    /// Converts ASCII letters to lowercase in place, copying a borrowed or
    /// shared value first when a byte changes (see `[u8]::make_ascii_lowercase`).
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBStr;
    /// let mut b = HipBStr::from(b"Art".as_slice());
    /// b.make_ascii_lowercase();
    /// assert_eq!(b, "art");
    /// ```
    #[inline]
    pub fn make_ascii_lowercase(&mut self) {
        // only copies a borrowed or shared value when a byte changes
        crate::vec_ops::ops::make_ascii_lowercase(self);
    }

    /// Converts ASCII letters to uppercase in place, copying a borrowed or
    /// shared value first when a byte changes (see `[u8]::make_ascii_uppercase`).
    #[inline]
    pub fn make_ascii_uppercase(&mut self) {
        crate::vec_ops::ops::make_ascii_uppercase(self);
    }

    /// A new `HipBStr` with ASCII letters in lowercase (see
    /// `[u8]::to_ascii_lowercase`), of this family rather than a `Vec<u8>`.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipBStr;
    /// let b = HipBStr::from("Art/\u{00C9}XAMPLE".as_bytes());
    /// assert_eq!(b.to_ascii_lowercase(), "art/\u{00C9}xample"); // ASCII only
    /// ```
    #[inline]
    #[must_use]
    pub fn to_ascii_lowercase(&self) -> Self {
        let mut result = self.clone();
        result.make_ascii_lowercase();
        result
    }

    /// A new `HipBStr` with ASCII letters in uppercase (see
    /// `[u8]::to_ascii_uppercase`), of this family rather than a `Vec<u8>`.
    #[inline]
    #[must_use]
    pub fn to_ascii_uppercase(&self) -> Self {
        let mut result = self.clone();
        result.make_ascii_uppercase();
        result
    }

    /// Appends a byte.
    #[inline]
    pub fn push(&mut self, byte: u8) {
        // SAFETY: no invariant on bytes
        unsafe { self.repr_mut().push(byte) }
    }

    /// Appends bytes (or a string, through `AsRef<[u8]>`).
    #[inline]
    pub fn push_slice(&mut self, addition: impl AsRef<[u8]>) {
        // SAFETY: no invariant on bytes
        unsafe { self.push_bytes(addition.as_ref()) }
    }

    /// Appends a character, UTF-8 encoded.
    #[inline]
    pub fn push_char(&mut self, ch: char) {
        self.push_slice(ch.encode_utf8(&mut [0; 4]));
    }

    /// Removes and returns the last byte.
    #[inline]
    pub fn pop(&mut self) -> Option<u8> {
        // SAFETY: no invariant on bytes
        unsafe { self.repr_mut() }.pop()
    }

    /// Shortens to `new_len` bytes; no-op if `new_len` is greater than the length.
    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        // SAFETY: no invariant on bytes
        unsafe { self.truncate_bytes(new_len) }
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> fmt::Display for Hip<enc::BStr, R> {
    /// Lossy UTF-8, like `BStr`'s `Display`.
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_inner(), f)
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> fmt::Write for Hip<enc::BStr, R> {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_slice(s);
        Ok(())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> AsRef<[u8]> for Hip<enc::BStr, R> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.bytes()
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> core::borrow::Borrow<[u8]> for Hip<enc::BStr, R> {
    /// Consistent with `Hash`: `BStr` hashes like `[u8]`.
    #[inline]
    fn borrow(&self) -> &[u8] {
        self.bytes()
    }
}

/// Conversions from plain bytes and strings, copying or adopting like
/// [`HipBytes`](crate::HipBytes).
macro_rules! impl_from_plain {
    ($($t:ty => |$v:ident| $e:expr),* $(,)?) => {$(
        impl<'a, R: crate::repr::ReprOps<'a>> From<$t> for Hip<enc::BStr, R> {
            #[inline]
            fn from($v: $t) -> Self {
                $e
            }
        }
    )*};
}

impl_from_plain!(
    &[u8] => |v| Self::from_inner(bstr_from_bytes(v)),
    &str => |v| Self::from_inner(bstr_from_bytes(v.as_bytes())),
    Vec<u8> => |v| Self::from_owned(BString::new(v)),
    String => |v| Self::from_owned(BString::new(v.into_bytes())),
    Box<[u8]> => |v| Self::from_owned(BString::new(v.into_vec())),
);

impl<'a, R: crate::repr::ReprOps<'a>, const N: usize> From<&[u8; N]> for Hip<enc::BStr, R> {
    #[inline]
    fn from(value: &[u8; N]) -> Self {
        Self::from_inner(bstr_from_bytes(value))
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<Hip<enc::BStr, R>> for String {
    type Error = crate::convert::ConvertError<Hip<enc::BStr, R>, core::str::Utf8Error>;

    /// Checks UTF-8 and preserves the original byte string on failure.
    ///
    /// # Errors
    ///
    /// Returns a [`ConvertError`](crate::ConvertError) with the original
    /// `HipBStr` (`into_source`) and a [`Utf8Error`](core::str::Utf8Error)
    /// (`reason`) if the bytes are not valid UTF-8.
    #[inline]
    fn try_from(value: Hip<enc::BStr, R>) -> Result<Self, Self::Error> {
        value.into_str().map(Self::from)
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<enc::BStr, R>> for Box<[u8]> {
    /// The bytes, reusing the buffer when the value uniquely owns it, copying
    /// otherwise (like `HipBytes`'s conversion).
    #[inline]
    fn from(value: Hip<enc::BStr, R>) -> Self {
        Vec::from(value.into_bstring()).into_boxed_slice()
    }
}

#[cfg(target_has_atomic = "ptr")]
impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<enc::BStr, R>> for alloc::sync::Arc<[u8]> {
    /// Copies the bytes into a shared slice, once (`HipBStr`'s own buffer
    /// cannot be adopted by std's pointer).
    #[inline]
    fn from(value: Hip<enc::BStr, R>) -> Self {
        Self::from(value.repr().as_slice())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<enc::BStr, R>> for alloc::rc::Rc<[u8]> {
    /// Copies the bytes into a shared slice, once (`HipBStr`'s own buffer
    /// cannot be adopted by std's pointer).
    #[inline]
    fn from(value: Hip<enc::BStr, R>) -> Self {
        Self::from(value.repr().as_slice())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<enc::BStr, R>> for Vec<u8> {
    /// O(1) when the value uniquely owns an adopted buffer.
    #[inline]
    fn from(value: Hip<enc::BStr, R>) -> Self {
        value.into_bstring().into()
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    /// The ASCII case methods must agree with the slice's, for every size, and
    /// leave the source alone.
    #[test]
    fn to_ascii_case_matches_slice() {
        use crate::{HipBStr, SmallBStr, TinyBStr};

        let long = format!("{}-Art/ÉXAMPLE-{}", "a/long/bstr/", "x".repeat(40));
        let samples: [&[u8]; 6] = [
            b"",
            b"abc",
            b"Art/\xC3\x89XAMPLE",
            b"aBc-123_\xC3\xA9",
            b"\xC3\x80\xC3\x89\xC3\x8E",
            long.as_bytes(),
        ];

        macro_rules! check {
            ($ty:ty) => {
                for bytes in samples {
                    let source = <$ty>::from(bytes);

                    let lower = source.to_ascii_lowercase();
                    assert_eq!(
                        lower.as_bytes(),
                        bytes.to_ascii_lowercase().as_slice(),
                        "{} lower on {bytes:?}",
                        stringify!($ty)
                    );

                    let upper = source.to_ascii_uppercase();
                    assert_eq!(
                        upper.as_bytes(),
                        bytes.to_ascii_uppercase().as_slice(),
                        "{} upper on {bytes:?}",
                        stringify!($ty)
                    );

                    // in place, and the source of the copy is untouched
                    let mut mutated = source.clone();
                    mutated.make_ascii_uppercase();
                    assert_eq!(mutated, upper);
                    assert_eq!(source.as_bytes(), bytes, "{} source", stringify!($ty));
                }
            };
        }
        check!(HipBStr);
        check!(SmallBStr);
        check!(TinyBStr);

        // non-ASCII bytes are left alone, and a shared value is copied
        let shared = HipBStr::from("aéz".as_bytes());
        let copy = shared.clone();
        assert_eq!(copy.to_ascii_uppercase(), "AéZ");
        assert_eq!(shared, HipBStr::from("aéz".as_bytes()));
    }

    use alloc::format;
    use alloc::vec::Vec;
    use core::fmt::Write;

    use ::bstr::{BString, ByteSlice};

    use crate::{HipBStr, HipBytes, HipStr, SmallBStr, TinyBStr};

    const LONG: &[u8] = b"a byte string that is definitely longer than any inline capacity";

    #[test]
    fn construct_and_read() {
        for b in [b"".as_slice(), b"ab", LONG, b"\xff\xfe"] {
            let h = SmallBStr::from(b);
            assert_eq!(h.as_bytes(), b);
            assert_eq!(h.as_bstr(), b.as_bstr());
            assert_eq!(h, b);
            assert_eq!(b, h);
            assert_eq!(h, BString::from(b));
            assert_eq!(h.len(), b.len());
        }
        assert_eq!(HipBStr::from("text"), "text");
        assert!(TinyBStr::from(b"ab").is_inline());
        assert!(TinyBStr::from(LONG).is_allocated());
    }

    #[test]
    fn deref_to_bstr_api() {
        let h = HipBStr::from(b"one\ntwo\n\xff".as_slice());
        assert_eq!(h.lines().count(), 3);
        assert_eq!(h.find("two"), Some(4));
        assert_eq!(format!("{h}"), "one\ntwo\n\u{FFFD}");
        assert_eq!(format!("{h:?}"), r#""one\ntwo\n\xff""#);
    }

    #[test]
    fn zero_copy_conversions() {
        let v = LONG.to_vec();
        let ptr = v.as_ptr();
        let b = HipBStr::from(v);
        assert_eq!(b.as_ptr(), ptr);
        let byt: HipBytes<'_> = b.clone().into_bytes();
        assert_eq!(byt.as_ptr(), ptr);
        let s: HipStr<'_> = b.clone().into_str().unwrap();
        assert_eq!(s.as_ptr(), ptr);
        assert_eq!(HipBStr::from(s).as_ptr(), ptr);
        drop(byt);
        assert_eq!(b.into_bstring().as_ptr(), ptr);
        let err = HipBStr::from(b"\xff".as_slice()).into_str().unwrap_err();
        assert_eq!(err.reason().valid_up_to(), 0);
        assert_eq!(err.into_source().as_bytes(), b"\xff");
    }

    #[test]
    fn mutation_and_consts() {
        const C: SmallBStr<'static> = SmallBStr::borrowed_bytes(b"static");
        const C2: SmallBStr<'static> = SmallBStr::from_static(b"static");
        assert_eq!(C, C2);
        const I: TinyBStr = TinyBStr::new();
        let mut m = C.clone();
        assert!(m.is_borrowed());
        m.push_char('é');
        m.push(b'!');
        write!(m, "{}", 1).unwrap();
        assert_eq!(m, "staticé!1");
        assert!(C.is_borrowed(), "copy on write");
        assert!(I.is_empty());
        let collected: TinyBStr = LONG.iter().copied().collect();
        assert_eq!(collected, LONG);
    }

    #[test]
    #[cfg(feature = "std")]
    fn hash_and_borrow_consistency() {
        let mut set = std::collections::HashSet::new();
        set.insert(crate::LocalTinyBStr::from(LONG));
        assert!(set.contains(LONG));
        assert!(set.contains(LONG.as_bstr()));
    }

    #[test]
    fn into_vec() {
        let v: Vec<u8> = TinyBStr::from(LONG).into();
        assert_eq!(v, LONG);
    }

    #[test]
    fn into_shared_slices() {
        let shared = HipBStr::from(LONG);
        for b in [
            HipBStr::from(&b"ab"[..]),
            HipBStr::borrowed(LONG.as_bstr()),
            HipBStr::from(LONG.to_vec()),
            shared.clone(),
        ] {
            let want = b.as_bytes().to_vec();
            let arc: alloc::sync::Arc<[u8]> = b.clone().into();
            let rc: alloc::rc::Rc<[u8]> = SmallBStr::from(&want[..]).into();
            assert_eq!((&*arc, &*rc), (&want[..], &want[..]));
        }
        assert_eq!(shared, LONG);
    }
}
