//! `bstr` interoperability, for every size.
//!
//! Strings implement `AsRef<BStr>` and comparisons with `BStr`/`BString`, but
//! not `Borrow<BStr>`: `str` and `BStr` hash differently, which would break
//! `Borrow`'s contract (lookups in hash maps would miss). Byte strings hash
//! like `BStr` and implement `Borrow<BStr>`.

#[cfg(feature = "bytes")]
use alloc::borrow::Cow;
#[cfg(feature = "str")]
use alloc::vec::Vec;
#[cfg(feature = "bytes")]
use core::borrow::Borrow;

#[cfg(feature = "str")]
use ::bstr::ByteVec;
#[cfg(any(feature = "bytes", feature = "str"))]
use ::bstr::{BStr, BString, ByteSlice};

#[cfg(feature = "bytes")]
use super::enc::Bytes;
#[cfg(feature = "str")]
use super::enc::Str;
#[cfg(any(feature = "bytes", feature = "str"))]
use super::hip::Hip;

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> AsRef<BStr> for Hip<Bytes, R> {
    #[inline]
    fn as_ref(&self) -> &BStr {
        self.bytes().as_bstr()
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> AsRef<BStr> for Hip<Str, R> {
    #[inline]
    fn as_ref(&self) -> &BStr {
        self.bytes().as_bstr()
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> Borrow<BStr> for Hip<Bytes, R> {
    #[inline]
    fn borrow(&self) -> &BStr {
        self.bytes().as_bstr()
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> From<&'a BStr> for Hip<Bytes, R> {
    /// Borrows when the representation supports it, copies otherwise.
    #[inline]
    fn from(value: &'a BStr) -> Self {
        Self::from_inner_borrowed(value.as_bytes())
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> From<BString> for Hip<Bytes, R> {
    /// Adopts the buffer when it does not fit inline for the 3-word types;
    /// the 2- and 1-word types copy it into their own buffer.
    #[inline]
    fn from(value: BString) -> Self {
        Self::from_owned(value.into())
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> From<Cow<'a, BStr>> for Hip<Bytes, R> {
    #[inline]
    fn from(value: Cow<'a, BStr>) -> Self {
        match value {
            Cow::Borrowed(b) => Self::from(b),
            Cow::Owned(o) => Self::from(o),
        }
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<Bytes, R>> for BString {
    /// O(1) when the value uniquely owns an adopted buffer.
    #[inline]
    fn from(value: Hip<Bytes, R>) -> Self {
        Self::from(value.into_owned_std())
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<&'a BStr> for Hip<Str, R> {
    type Error = ::bstr::Utf8Error;

    /// Borrows when the representation supports it, copies otherwise.
    #[inline]
    fn try_from(value: &'a BStr) -> Result<Self, Self::Error> {
        value.to_str().map(Self::from_inner_borrowed)
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<BString> for Hip<Str, R> {
    type Error = ::bstr::FromUtf8Error;

    /// Adopts the buffer when it does not fit inline for the 3-word types;
    /// the 2- and 1-word types copy it into their own buffer.
    #[inline]
    fn try_from(value: BString) -> Result<Self, Self::Error> {
        Vec::<u8>::from(value).into_string().map(Self::from_owned)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::{HipStr, SmallBytes, TinyStr};

    const LONG: &str = "a string that is definitely longer than any inline capacity";

    #[test]
    fn conversions() {
        let b = SmallBytes::from(LONG.as_bytes().as_bstr());
        assert!(b.is_borrowed());
        assert_eq!(b, LONG.as_bytes().as_bstr());
        assert_eq!(BString::from(b.clone()), LONG.as_bytes().as_bstr());
        let s = TinyStr::try_from(BString::from(LONG)).unwrap();
        assert_eq!(s, BString::from(LONG));
        let s = HipStr::try_from(LONG.as_bytes().as_bstr()).unwrap();
        assert!(s.is_borrowed());
        assert!(HipStr::try_from(b"\xff".as_bstr()).is_err());
        let r: &BStr = s.as_ref();
        assert_eq!(r, LONG);
    }

    #[test]
    #[cfg(feature = "std")]
    fn borrow_bstr_hash_consistency() {
        let mut set = std::collections::HashSet::new();
        set.insert(crate::HipBytes::from(LONG.as_bytes()));
        assert!(set.contains(LONG.as_bytes().as_bstr()));
    }
}
