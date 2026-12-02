//! Opt-in `rkyv` support.
//!
//! Archived values use rkyv's `ArchivedString` and `ArchivedVec<u8>` forms,
//! so strings and byte strings serialize using rkyv's portable representations.

use alloc::ffi::CString;
use alloc::string::String;
use alloc::vec::Vec;

use rancor::{Fallible, Source};
use rkyv::{
    Archive, Deserialize, Place, Serialize,
    rc::{ArchivedRc, RcFlavor, RcResolver},
    ser::{Sharing, Writer},
};

use super::enc::{Bytes, Str};
use super::hip::Hip;
use super::repr::Repr;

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
        Ok(Hip::from_owned(String::from(self.get())))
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
        Ok(Hip::from_owned(Vec::from(self.get())))
    }
}

#[cfg(feature = "cstr")]
impl<'a, R: Repr<'a>> Archive for Hip<super::enc::CStr, R> {
    type Archived = ArchivedRc<[u8], RcFlavor>;
    type Resolver = RcResolver;

    fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
        ArchivedRc::resolve_from_ref(self.as_inner().to_bytes(), resolver, out);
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
            self.as_inner().to_bytes(),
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
        let value = CString::new(self.get()).map_err(|error| {
            D::Error::new(error)
        })?;
        Ok(Hip::from_owned(value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{HipBytes, HipStr};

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
