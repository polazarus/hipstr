//! Opt-in `rkyv` support.
//!
//! Archived values use rkyv's shared `ArchivedRc` representation, preserving
//! shared heap buffers when identical values are serialized together.

use core::ffi::CStr;

use rancor::{Fallible, Source};
use rkyv::{
    Archive, Deserialize, Place, Serialize,
    rc::{ArchivedRc, RcFlavor, RcResolver},
    ser::{Sharing, Writer},
};

use super::enc::{Bytes, Str};
use super::hip::Hip;
use super::inline::Inline;
use super::repr::Repr;

#[derive(Debug)]
struct InlineCapacityError;

impl core::fmt::Display for InlineCapacityError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str("archived value exceeds inline capacity")
    }
}

impl core::error::Error for InlineCapacityError {}

#[cfg(feature = "str")]
impl<'a, R: Repr<'a>> Archive for Hip<Str, R> {
    type Archived = ArchivedRc<str, RcFlavor>;
    type Resolver = RcResolver;

    fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
        ArchivedRc::resolve_from_ref(self.as_inner(), resolver, out);
    }
}

#[cfg(feature = "str")]
impl<'a, R: Repr<'a>, S> Serialize<S> for Hip<Str, R>
where
    S: Fallible + Writer + Sharing + ?Sized,
    S::Error: Source,
    str: rkyv::SerializeUnsized<S>,
{
    fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
        ArchivedRc::<str, RcFlavor>::serialize_from_ref(self.as_inner(), serializer)
    }
}

#[cfg(feature = "str")]
impl<'a, R: Repr<'a>, D: Fallible + ?Sized> Deserialize<Hip<Str, R>, D>
    for ArchivedRc<str, RcFlavor>
{
    fn deserialize(&self, _deserializer: &mut D) -> Result<Hip<Str, R>, D::Error> {
        Ok(Hip::from_inner(self.get()))
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: Repr<'a>> Archive for Hip<Bytes, R> {
    type Archived = ArchivedRc<[u8], RcFlavor>;
    type Resolver = RcResolver;

    fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
        ArchivedRc::resolve_from_ref(self.bytes(), resolver, out);
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: Repr<'a>, S> Serialize<S> for Hip<Bytes, R>
where
    S: Fallible + Writer + Sharing + ?Sized,
    [u8]: rkyv::SerializeUnsized<S>,
    S::Error: Source,
{
    fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
        ArchivedRc::<[u8], RcFlavor>::serialize_from_ref(self.bytes(), serializer)
    }
}

#[cfg(feature = "bytes")]
impl<'a, R: Repr<'a>, D: Fallible + ?Sized> Deserialize<Hip<Bytes, R>, D>
    for ArchivedRc<[u8], RcFlavor>
where
    D::Error: Source,
{
    fn deserialize(&self, _deserializer: &mut D) -> Result<Hip<Bytes, R>, D::Error> {
        Ok(Hip::from_inner(self.get()))
    }
}

#[cfg(feature = "cstr")]
impl<'a, R: Repr<'a>> Archive for Hip<super::enc::CStr, R> {
    type Archived = ArchivedRc<[u8], RcFlavor>;
    type Resolver = RcResolver;

    fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
        ArchivedRc::resolve_from_ref(self.as_inner().to_bytes_with_nul(), resolver, out);
    }
}

#[cfg(feature = "cstr")]
impl<'a, R: Repr<'a>, S> Serialize<S> for Hip<super::enc::CStr, R>
where
    S: Fallible + Writer + Sharing + ?Sized,
    [u8]: rkyv::SerializeUnsized<S>,
    S::Error: Source,
{
    fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
        ArchivedRc::<[u8], RcFlavor>::serialize_from_ref(
            self.as_inner().to_bytes_with_nul(),
            serializer,
        )
    }
}

#[cfg(feature = "cstr")]
impl<'a, R: Repr<'a>, D: Fallible + ?Sized> Deserialize<Hip<super::enc::CStr, R>, D>
    for ArchivedRc<[u8], RcFlavor>
where
    D::Error: Source,
{
    fn deserialize(&self, _deserializer: &mut D) -> Result<Hip<super::enc::CStr, R>, D::Error> {
        let value = CStr::from_bytes_with_nul(self.get())
            .map_err(|error| D::Error::new(error))?;
        Ok(Hip::from_inner(value))
    }
}

#[cfg(feature = "str")]
impl<const N: usize> Archive for Inline<Str, N> {
    type Archived = ArchivedRc<str, RcFlavor>;
    type Resolver = RcResolver;

    fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
        ArchivedRc::resolve_from_ref(self.as_inner(), resolver, out);
    }
}

#[cfg(feature = "str")]
impl<const N: usize, S> Serialize<S> for Inline<Str, N>
where
    S: Fallible + Writer + Sharing + ?Sized,
    S::Error: Source,
    str: rkyv::SerializeUnsized<S>,
{
    fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
        ArchivedRc::<str, RcFlavor>::serialize_from_ref(self.as_inner(), serializer)
    }
}

#[cfg(feature = "str")]
impl<const N: usize, D: Fallible + ?Sized> Deserialize<Inline<Str, N>, D>
    for ArchivedRc<str, RcFlavor>
where
    D::Error: Source,
{
    fn deserialize(&self, _deserializer: &mut D) -> Result<Inline<Str, N>, D::Error> {
        Inline::try_from_inner(self.get())
            .map_err(|_| D::Error::new(InlineCapacityError))
    }
}

#[cfg(feature = "bytes")]
impl<const N: usize> Archive for Inline<Bytes, N> {
    type Archived = ArchivedRc<[u8], RcFlavor>;
    type Resolver = RcResolver;

    fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
        ArchivedRc::resolve_from_ref(self.bytes(), resolver, out);
    }
}

#[cfg(feature = "bytes")]
impl<const N: usize, S> Serialize<S> for Inline<Bytes, N>
where
    S: Fallible + Writer + Sharing + ?Sized,
    [u8]: rkyv::SerializeUnsized<S>,
    S::Error: Source,
{
    fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
        ArchivedRc::<[u8], RcFlavor>::serialize_from_ref(self.bytes(), serializer)
    }
}

#[cfg(feature = "bytes")]
impl<const N: usize, D: Fallible + ?Sized> Deserialize<Inline<Bytes, N>, D>
    for ArchivedRc<[u8], RcFlavor>
where
    D::Error: Source,
{
    fn deserialize(&self, _deserializer: &mut D) -> Result<Inline<Bytes, N>, D::Error> {
        Inline::try_from_inner(self.get())
            .map_err(|_| D::Error::new(InlineCapacityError))
    }
}

#[cfg(feature = "cstr")]
impl<const N: usize> Archive for Inline<super::enc::CStr, N> {
    type Archived = ArchivedRc<[u8], RcFlavor>;
    type Resolver = RcResolver;

    fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
        ArchivedRc::resolve_from_ref(self.as_inner().to_bytes_with_nul(), resolver, out);
    }
}

#[cfg(feature = "cstr")]
impl<const N: usize, S> Serialize<S> for Inline<super::enc::CStr, N>
where
    S: Fallible + Writer + Sharing + ?Sized,
    [u8]: rkyv::SerializeUnsized<S>,
    S::Error: Source,
{
    fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
        ArchivedRc::<[u8], RcFlavor>::serialize_from_ref(
            self.as_inner().to_bytes_with_nul(),
            serializer,
        )
    }
}

#[cfg(feature = "cstr")]
impl<const N: usize, D: Fallible + ?Sized> Deserialize<Inline<super::enc::CStr, N>, D>
    for ArchivedRc<[u8], RcFlavor>
where
    D::Error: Source,
{
    fn deserialize(&self, _deserializer: &mut D) -> Result<Inline<super::enc::CStr, N>, D::Error> {
        let value = CStr::from_bytes_with_nul(self.get())
            .map_err(|error| D::Error::new(error))?;
        Inline::try_from_inner(value)
            .map_err(|_| D::Error::new(InlineCapacityError))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{HipBytes, HipCStr, HipStr};
    use crate::inline::{InlineBytes, InlineStr};

    #[test]
    fn string_round_trip() {
        let value = HipStr::from("a string that is definitely not inline");
        let bytes = rkyv::to_bytes::<rancor::Error>(&value).unwrap();
        let archived = rkyv::access::<<HipStr<'static> as Archive>::Archived, rancor::Error>(
            &bytes,
        )
        .unwrap();
        assert_eq!(archived.get(), value.as_str());

        let deserialized =
            rkyv::api::high::deserialize::<HipStr<'static>, rancor::Error>(archived)
                .unwrap();
        assert_eq!(deserialized, value);
    }

    #[test]
    fn bytes_round_trip() {
        let value = HipBytes::from(b"a byte string that is definitely not inline".as_slice());
        let bytes = rkyv::to_bytes::<rancor::Error>(&value).unwrap();
        let archived =
            rkyv::access::<<HipBytes<'static> as Archive>::Archived, rancor::Error>(&bytes)
                .unwrap();
        assert_eq!(archived.get(), value.as_slice());

        let deserialized =
            rkyv::api::high::deserialize::<HipBytes<'static>, rancor::Error>(archived)
                .unwrap();
        assert_eq!(deserialized, value);
    }

    #[test]
    fn c_string_round_trip() {
        let value = HipCStr::from(c"hello");
        let bytes = rkyv::to_bytes::<rancor::Error>(&value).unwrap();
        let archived =
            rkyv::access::<<HipCStr<'static> as Archive>::Archived, rancor::Error>(&bytes)
                .unwrap();
        assert_eq!(archived.get(), value.as_c_str().to_bytes_with_nul());

        let deserialized =
            rkyv::api::high::deserialize::<HipCStr<'static>, rancor::Error>(archived)
                .unwrap();
        assert_eq!(deserialized, value);
    }

    #[test]
    fn inline_round_trips() {
        let string = InlineStr::<16>::try_inline("hello").unwrap();
        let string_bytes = rkyv::to_bytes::<rancor::Error>(&string).unwrap();
        let string_archived =
            rkyv::access::<<InlineStr<16> as Archive>::Archived, rancor::Error>(&string_bytes)
                .unwrap();
        let string_back =
            rkyv::api::high::deserialize::<InlineStr<16>, rancor::Error>(string_archived)
                .unwrap();
        assert_eq!(string_back, "hello");

        let bytes = InlineBytes::<16>::try_inline(b"hello").unwrap();
        let byte_bytes = rkyv::to_bytes::<rancor::Error>(&bytes).unwrap();
        let bytes_archived =
            rkyv::access::<<InlineBytes<16> as Archive>::Archived, rancor::Error>(&byte_bytes)
                .unwrap();
        let bytes_back =
            rkyv::api::high::deserialize::<InlineBytes<16>, rancor::Error>(bytes_archived)
                .unwrap();
        assert_eq!(bytes_back.as_slice(), b"hello");
    }

    #[test]
    fn duplicate_heap_strings_share_in_archive() {
        let value = HipStr::from("a shared string that is definitely not inline");
        let pair = (value.clone(), value.clone());
        let bytes = rkyv::to_bytes::<rancor::Error>(&pair).unwrap();
        let archived =
            rkyv::access::<rkyv::Archived<(HipStr<'static>, HipStr<'static>)>, rancor::Error>(
                &bytes,
            )
            .unwrap();

        let first = &archived.0;
        let second = &archived.1;
        assert_eq!(first.get(), second.get());
    }
}
