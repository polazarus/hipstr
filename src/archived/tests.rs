use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use rkyv::rancor::Error;
use rkyv::util::AlignedVec;
use rkyv::{Archive, Deserialize};

use super::{ArchivedHipBytes, ArchivedHipStr};
use crate::inline::{InlineBytes, InlineStr};
use crate::{HipBytes, HipCStr, HipStr, LocalHipStr, LocalSmallStr, SmallStr, TinyStr};

const LONG: &str = "a string long enough to live on the heap, not inline";

fn to_bytes<
    T: for<'a> rkyv::Serialize<
            rkyv::api::high::HighSerializer<
                AlignedVec,
                rkyv::ser::allocator::ArenaHandle<'a>,
                Error,
            >,
        >,
>(
    value: &T,
) -> AlignedVec {
    rkyv::to_bytes::<Error>(value).unwrap()
}

fn access<T: Archive>(bytes: &[u8]) -> &T::Archived
where
    T::Archived: rkyv::Portable
        + for<'a> rkyv::bytecheck::CheckBytes<rkyv::api::high::HighValidator<'a, Error>>,
{
    rkyv::access::<T::Archived, Error>(bytes).unwrap()
}

fn deserialize<T: Archive>(archived: &T::Archived) -> T
where
    T::Archived: Deserialize<T, rkyv::api::high::HighDeserializer<Error>>,
{
    rkyv::deserialize::<T, Error>(archived).unwrap()
}

/// A heap value with two handles on its buffer.
fn shared(s: &str) -> HipStr<'static> {
    let value = HipStr::from(String::from(s));
    assert!(!value.is_inline() && !value.is_borrowed());
    value
}

#[test]
fn round_trip_every_size_and_family() {
    for s in ["", "short", LONG] {
        let value = HipStr::from(s);
        assert_eq!(
            deserialize::<HipStr>(access::<HipStr>(&to_bytes(&value))),
            s
        );
        let value = SmallStr::from(s);
        assert_eq!(
            deserialize::<SmallStr>(access::<SmallStr>(&to_bytes(&value))),
            s
        );
        let value = TinyStr::from(s);
        assert_eq!(
            deserialize::<TinyStr>(access::<TinyStr>(&to_bytes(&value))),
            s
        );
        let value = LocalSmallStr::from(s);
        let bytes = to_bytes(&value);
        let archived = access::<LocalSmallStr>(&bytes);
        assert_eq!(archived.as_str(), s);
        assert_eq!(*archived, value);
        assert_eq!(deserialize::<LocalSmallStr>(archived), s);

        let value = HipBytes::from(s.as_bytes());
        let bytes = to_bytes(&value);
        let archived = access::<HipBytes>(&bytes);
        assert_eq!(archived.as_slice(), s.as_bytes());
        assert_eq!(deserialize::<HipBytes>(archived), value);

        let c = alloc::ffi::CString::new(s).unwrap();
        let value = HipCStr::from(c.as_c_str());
        let bytes = to_bytes(&value);
        let archived = access::<HipCStr>(&bytes);
        assert_eq!(archived.as_c_str(), c.as_c_str());
        assert_eq!(deserialize::<HipCStr>(archived), value);
    }
}

#[test]
fn round_trip_inline_types() {
    let value = InlineStr::<16>::try_inline("hello").unwrap();
    let bytes = to_bytes(&value);
    let archived = access::<InlineStr<16>>(&bytes);
    assert_eq!(*archived, "hello");
    assert_eq!(deserialize::<InlineStr<16>>(archived), "hello");
    // the archive is the same as a `HipStr`'s
    assert_eq!(deserialize::<HipStr>(archived), "hello");

    let value = InlineBytes::<8>::try_inline(b"bytes").unwrap();
    let bytes = to_bytes(&value);
    let archived = access::<InlineBytes<8>>(&bytes);
    assert_eq!(deserialize::<InlineBytes<8>>(archived).as_slice(), b"bytes");
}

#[test]
fn inline_too_small_is_an_error() {
    let bytes = to_bytes(&HipStr::from("hello world"));
    let archived = access::<HipStr>(&bytes);
    let result = rkyv::deserialize::<InlineStr<4>, Error>(archived);
    assert!(result.is_err());
}

#[test]
fn clones_are_archived_once() {
    let value = shared(LONG);
    let one = to_bytes(&value);
    let pair = (value.clone(), value.clone());
    let two = to_bytes(&pair);
    // one buffer, and a second 16-byte record (plus alignment)
    assert!(two.len() < one.len() + 24, "{} vs {}", two.len(), one.len());
    let archived = access::<(HipStr, HipStr)>(&two);
    assert_eq!(archived.0.as_str().as_ptr(), archived.1.as_str().as_ptr());
    assert_eq!(archived.0, LONG);
    assert_eq!(archived.1, LONG);

    // and deserialized as one buffer
    let (a, b) = deserialize::<(HipStr, HipStr)>(archived);
    assert_eq!(a, LONG);
    assert_eq!(a.as_ptr(), b.as_ptr());
}

#[test]
fn slices_share_the_buffer_and_keep_their_bytes() {
    let value = shared(LONG);
    // a prefix starts at the same byte: the case keyed by address breaks
    let values: Vec<HipStr> = vec![
        value.clone(),
        value.slice(0..30),
        value.slice(2..40),
        value.slice(25..), // 27 bytes: still on the heap
        value.slice(1..4), // short: inline
    ];
    let bytes = to_bytes(&values);
    // the same values, each with a buffer of its own
    let copies: Vec<HipStr> = values
        .iter()
        .map(|v| HipStr::from(String::from(v.as_str())))
        .collect();
    let copied = to_bytes(&copies);
    // the buffer once (52 bytes), instead of 52 + 30 + 38 + 27 (give or take
    // the alignment padding of the records)
    assert!(
        bytes.len() + 30 + 38 + 27 <= copied.len() + 3,
        "{} vs {}",
        bytes.len(),
        copied.len()
    );

    let archived = access::<Vec<HipStr>>(&bytes);
    for (archived, value) in archived.iter().zip(&values) {
        assert_eq!(archived, value);
    }
    let base = archived[0].as_str().as_ptr();
    assert_eq!(archived[1].as_str().as_ptr(), base);
    assert_eq!(archived[2].as_str().as_ptr(), base.wrapping_add(2));
    assert_eq!(archived[3].as_str().as_ptr(), base.wrapping_add(25));

    let back = deserialize::<Vec<HipStr>>(archived);
    assert_eq!(back, values);
    let base = back[0].as_ptr();
    assert_eq!(back[1].as_ptr(), base);
    assert_eq!(back[2].as_ptr(), base.wrapping_add(2));
    assert_eq!(back[3].as_ptr(), base.wrapping_add(25));
    assert!(back[4].is_inline());
}

#[test]
fn families_share_one_buffer() {
    let string = shared(LONG);
    let bytes: HipBytes = string.clone().into_bytes();
    assert_eq!(string.as_ptr(), bytes.as_ptr());
    let archive = to_bytes(&(string.clone(), bytes.slice(0..10).clone(), bytes));
    let archived = access::<(HipStr, HipBytes, HipBytes)>(&archive);
    assert_eq!(archived.0, LONG);
    assert_eq!(archived.1, &LONG.as_bytes()[..10]);
    assert_eq!(archived.0.as_str().as_ptr(), archived.2.as_slice().as_ptr());

    let (s, b10, b) = deserialize::<(HipStr, HipBytes, HipBytes)>(archived);
    assert_eq!(s, LONG);
    assert_eq!(b10, &LONG.as_bytes()[..10]);
    assert_eq!(s.as_ptr(), b.as_ptr());
}

#[test]
fn borrowed_and_unique_values_are_copied() {
    static TEXT: &str = "a borrowed string that is long enough for the heap";
    let pair = (HipStr::borrowed(TEXT), HipStr::borrowed(&TEXT[..5]));
    let archived_bytes = to_bytes(&pair);
    let archived = access::<(HipStr, HipStr)>(&archived_bytes);
    assert_eq!(archived.0, TEXT);
    assert_eq!(archived.1, &TEXT[..5]);

    // a unique heap value: its bytes only, not its spare capacity
    let mut unique = HipStr::from(String::with_capacity(1000));
    unique.push_str(LONG);
    let bytes = to_bytes(&unique);
    assert!(bytes.len() < LONG.len() + 24);
    assert_eq!(deserialize::<HipStr>(access::<HipStr>(&bytes)), LONG);
}

#[test]
fn sharing_per_target_type() {
    let value = shared(LONG);
    let bytes = to_bytes(&(value.clone(), value.clone(), value.clone(), value));
    let archived = access::<(HipStr, HipStr, HipStr, HipStr)>(&bytes);
    // the archived type does not depend on the size or backend: read the
    // same buffer as four types
    let (a, b, c, d) = deserialize::<(HipStr, LocalHipStr, TinyStr, LocalHipStr)>(archived);
    assert_eq!(a, LONG);
    assert_eq!(b, LONG);
    assert_eq!(c, LONG);
    assert_eq!(d, LONG);
    // one buffer per target type: the two `LocalHipStr` share theirs
    assert_eq!(b.as_ptr(), d.as_ptr());
    assert_ne!(a.as_ptr(), b.as_ptr());
    assert_ne!(a.as_ptr(), c.as_ptr());
    assert_ne!(b.as_ptr(), c.as_ptr());
}

#[test]
fn small_and_tiny_share_whole_buffers() {
    let value = SmallStr::from(String::from(LONG));
    let bytes = to_bytes(&(value.clone(), value));
    let (a, b) = deserialize::<(SmallStr, SmallStr)>(access::<(SmallStr, SmallStr)>(&bytes));
    assert_eq!(a.as_ptr(), b.as_ptr());

    let value = TinyStr::from(String::from(LONG));
    let bytes = to_bytes(&(value.clone(), value));
    let (a, b) = deserialize::<(TinyStr, TinyStr)>(access::<(TinyStr, TinyStr)>(&bytes));
    assert_eq!(a, LONG);
    assert_eq!(a.as_ptr(), b.as_ptr());
}

#[test]
fn small_reads_a_slice_as_a_copy() {
    // `SmallStr` cannot hold a view past the start of a buffer
    let value = shared(LONG);
    let bytes = to_bytes(&(value.clone(), value.slice(5..)));
    let (a, b) = deserialize::<(SmallStr, SmallStr)>(access::<(HipStr, HipStr)>(&bytes));
    assert_eq!(a, LONG);
    assert_eq!(b, &LONG[5..]);
}

#[test]
fn unique_backend_round_trips() {
    type Unique = crate::str::HipStr<'static, crate::Unique>;
    let value = Unique::from(String::from(LONG));
    let bytes = to_bytes(&(value.clone(), value.slice(3..30)));
    let (a, b) = deserialize::<(Unique, Unique)>(access::<(Unique, Unique)>(&bytes));
    assert_eq!(a, LONG);
    assert_eq!(b, &LONG[3..30]);
}

/// The root record: the buffer pointer (offset, length), then `start`, `len`.
fn root_words(bytes: &mut [u8]) -> &mut [u8] {
    let n = bytes.len();
    &mut bytes[n - 16..]
}

fn set_word(record: &mut [u8], index: usize, value: u32) {
    record[index * 4..index * 4 + 4].copy_from_slice(&value.to_le_bytes());
}

#[test]
fn validation_rejects_bad_ranges() {
    let base = to_bytes(&HipStr::from(LONG));
    assert!(rkyv::access::<ArchivedHipStr, Error>(&base).is_ok());

    let mut bytes = base.clone();
    set_word(root_words(&mut bytes), 3, 1000); // len
    assert!(rkyv::access::<ArchivedHipStr, Error>(&bytes).is_err());

    let mut bytes = base.clone();
    set_word(root_words(&mut bytes), 2, 50); // start
    assert!(rkyv::access::<ArchivedHipStr, Error>(&bytes).is_err());

    let mut bytes = base.clone();
    set_word(root_words(&mut bytes), 2, u32::MAX); // start + len overflows
    assert!(rkyv::access::<ArchivedHipStr, Error>(&bytes).is_err());
}

#[test]
fn validation_checks_the_encoding() {
    // a byte string read as a string: invalid UTF-8
    let bytes = to_bytes(&HipBytes::from(&b"caf\xe9 au lait"[..]));
    assert!(rkyv::access::<ArchivedHipBytes, Error>(&bytes).is_ok());
    assert!(rkyv::access::<ArchivedHipStr, Error>(&bytes).is_err());

    // UTF-8, but cut inside a char
    let mut bytes = to_bytes(&HipStr::from("é and more text"));
    set_word(root_words(&mut bytes), 3, 1);
    assert!(rkyv::access::<ArchivedHipStr, Error>(&bytes).is_err());

    // no NUL, or an interior one, read as a C string
    let bytes = to_bytes(&HipBytes::from(&b"no nul"[..]));
    assert!(rkyv::access::<super::ArchivedHipCStr, Error>(&bytes).is_err());
    let bytes = to_bytes(&HipBytes::from(&b"in\0side\0"[..]));
    assert!(rkyv::access::<super::ArchivedHipCStr, Error>(&bytes).is_err());
}

#[test]
fn archived_traits() {
    let bytes = to_bytes(&(HipStr::from("a"), HipStr::from("b")));
    let archived = access::<(HipStr, HipStr)>(&bytes);
    assert!(archived.0 < archived.1);
    assert_ne!(archived.0, archived.1);
    assert_eq!(alloc::format!("{:?} {}", archived.0, archived.1), "\"a\" b");
    assert_eq!(archived.0.len(), 1); // through `Deref<Target = str>`
    let s: &str = archived.1.as_ref();
    assert_eq!(s, "b");
}

#[cfg(feature = "bstr")]
#[test]
fn bstr_shares_with_bytes() {
    use crate::HipBStr;
    let bytes = HipBytes::from(alloc::vec::Vec::from(LONG.as_bytes()));
    let bstr: HipBStr = bytes.clone().convert();
    assert_eq!(bstr.as_ptr(), bytes.as_ptr());
    let archive = to_bytes(&(bytes, bstr));
    let archived = access::<(HipBytes, HipBStr)>(&archive);
    assert_eq!(archived.1, bstr::BStr::new(LONG));
    assert_eq!(archived.0.as_slice().as_ptr(), archived.1.as_ptr());
    let (b, s) = deserialize::<(HipBytes, HipBStr)>(archived);
    assert_eq!(b.as_ptr(), s.as_ptr());
}

#[test]
fn tiny_reads_a_prefix_as_a_copy() {
    // `TinyStr` keeps its length in the buffer: it cannot hold a prefix of a
    // shared one
    let value = shared(LONG);
    let bytes = to_bytes(&(value.clone(), value.slice(0..40)));
    let (a, b) = deserialize::<(TinyStr, TinyStr)>(access::<(HipStr, HipStr)>(&bytes));
    assert_eq!(a, LONG);
    assert_eq!(b, &LONG[..40]);
    assert_ne!(a.as_ptr(), b.as_ptr());
}

#[test]
fn empty_range_of_a_heap_buffer() {
    let value = shared(LONG);
    let mut bytes = to_bytes(&value);
    set_word(root_words(&mut bytes), 3, 0); // len
    let archived = access::<HipStr>(&bytes);
    assert_eq!(*archived, "");
    assert_eq!(deserialize::<HipStr>(archived), "");
    assert_eq!(deserialize::<TinyStr>(archived), "");
}

#[test]
fn errors_say_why() {
    // `rancor::Error` keeps the message only with debug assertions
    use rkyv::rancor::BoxedError;

    let bytes = to_bytes(&HipBytes::from(&b"caf\xe9 au lait"[..]));
    let error = rkyv::access::<ArchivedHipStr, BoxedError>(&bytes).unwrap_err();
    assert!(
        alloc::format!("{error}").contains("invalid UTF-8"),
        "{error}"
    );

    let mut bytes = to_bytes(&HipStr::from(LONG));
    set_word(root_words(&mut bytes), 3, 1000);
    let error = rkyv::access::<ArchivedHipStr, BoxedError>(&bytes).unwrap_err();
    assert!(
        alloc::format!("{error}").contains("outside its buffer"),
        "{error}"
    );

    let bytes = to_bytes(&HipBytes::from(&b"no nul"[..]));
    let error = rkyv::access::<super::ArchivedHipCStr, BoxedError>(&bytes).unwrap_err();
    assert!(alloc::format!("{error}").contains("C string"), "{error}");
}

/// Adds up the bytes it is fed: enough to compare two hashes.
#[derive(Default)]
struct SumHasher(u64);

impl core::hash::Hasher for SumHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = self.0.wrapping_mul(31).wrapping_add(u64::from(byte));
        }
    }
}

fn hash<T: core::hash::Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = SumHasher::default();
    value.hash(&mut hasher);
    core::hash::Hasher::finish(&hasher)
}

#[test]
fn comparisons_with_the_borrowed_forms() {
    let bytes = to_bytes(&HipStr::from(LONG));
    let archived = access::<HipStr>(&bytes);
    assert!(*archived == *LONG);
    assert!(*archived == LONG);
    assert_eq!(hash(archived), hash(LONG));

    let bytes = to_bytes(&HipBytes::from(LONG.as_bytes()));
    let archived = access::<HipBytes>(&bytes);
    assert!(*archived == *LONG.as_bytes());
    assert!(*archived == LONG.as_bytes());

    let bytes = to_bytes(&HipCStr::from(c"a C string"));
    let archived = access::<HipCStr>(&bytes);
    assert!(*archived == *c"a C string");
    assert!(*archived == c"a C string");
}

#[cfg(feature = "bstr")]
#[test]
fn comparisons_with_bstr() {
    use crate::HipBStr;
    let bytes = to_bytes(&HipBStr::from(LONG));
    let archived = access::<HipBStr>(&bytes);
    assert!(*archived == *bstr::BStr::new(LONG));
    assert!(*archived == bstr::BStr::new(LONG));
}

#[test]
fn validation_checks_the_buffer_pointer() {
    let mut bytes = to_bytes(&shared(LONG));
    set_word(root_words(&mut bytes), 0, 0x4000_0000); // out of the archive
    assert!(rkyv::access::<ArchivedHipStr, Error>(&bytes).is_err());
}

#[cfg(target_pointer_width = "64")]
#[test]
fn lengths_must_fit_the_pointers() {
    assert!(super::fits::<Error>(u32::MAX as usize).is_ok());
    assert!(super::fits::<Error>(u32::MAX as usize + 1).is_err());
}

/// A serializer and deserializer whose writes, sharing or pooling fail on
/// demand.
#[derive(Clone, Copy, Default)]
struct Failing {
    pos: usize,
    write: bool,
    share: bool,
}

fn fail() -> rkyv::rancor::BoxedError {
    use rkyv::rancor::Source;
    Source::new(super::ArchiveError("failing on purpose"))
}

impl rkyv::ser::Positional for Failing {
    fn pos(&self) -> usize {
        self.pos
    }
}

impl rkyv::ser::Writer<rkyv::rancor::BoxedError> for Failing {
    fn write(&mut self, bytes: &[u8]) -> Result<(), rkyv::rancor::BoxedError> {
        // empty writes pass, so that the padding of an empty value fails
        if self.write && !bytes.is_empty() {
            return Err(fail());
        }
        self.pos += bytes.len();
        Ok(())
    }
}

impl rkyv::ser::Sharing<rkyv::rancor::BoxedError> for Failing {
    fn start_sharing(&mut self, _: usize) -> rkyv::ser::sharing::SharingState {
        rkyv::ser::sharing::SharingState::Started
    }

    fn finish_sharing(&mut self, _: usize, _: usize) -> Result<(), rkyv::rancor::BoxedError> {
        if self.share { Err(fail()) } else { Ok(()) }
    }
}

impl rkyv::de::Pooling<rkyv::rancor::BoxedError> for Failing {
    fn start_pooling(&mut self, _: usize) -> rkyv::de::PoolingState {
        rkyv::de::PoolingState::Started
    }

    unsafe fn finish_pooling(
        &mut self,
        _: usize,
        ptr: rkyv::de::ErasedPtr,
        drop: unsafe fn(rkyv::de::ErasedPtr),
    ) -> Result<(), rkyv::rancor::BoxedError> {
        // this pool owns what it is given, and lets it go at once
        // SAFETY: `drop` takes `ptr` (contract of `finish_pooling`)
        unsafe { drop(ptr) };
        Err(fail())
    }
}

type FailingSerializer<'a> =
    rkyv::ser::Serializer<Failing, rkyv::ser::allocator::ArenaHandle<'a>, Failing>;

fn serialize_with<T>(value: &T, failing: Failing) -> Result<(), rkyv::rancor::BoxedError>
where
    T: for<'a> rkyv::Serialize<
            rkyv::rancor::Strategy<FailingSerializer<'a>, rkyv::rancor::BoxedError>,
        >,
{
    let mut arena = rkyv::ser::allocator::Arena::new();
    // the writer and the sharing state, each failing as told
    let mut serializer = rkyv::ser::Serializer::new(failing, arena.acquire(), failing);
    value
        .serialize(rkyv::rancor::Strategy::wrap(&mut serializer))
        .map(drop)
}

#[test]
fn serializer_errors_are_passed_on() {
    let writes = || Failing {
        write: true,
        ..Failing::default()
    };
    let shares = || Failing {
        share: true,
        ..Failing::default()
    };
    let heap = shared(LONG);
    let clone = heap.clone();

    // own bytes, and the padding of an empty value
    assert!(serialize_with(&HipStr::borrowed(LONG), writes()).is_err());
    assert!(serialize_with(&HipStr::new(), writes()).is_err());
    assert!(serialize_with(&InlineStr::<16>::new(), writes()).is_err());
    // a shared buffer
    assert!(serialize_with(&heap, writes()).is_err());
    assert!(serialize_with(&heap, shares()).is_err());
    assert!(serialize_with(&heap, Failing::default()).is_ok());
    drop(clone);
}

#[test]
fn deserializer_errors_are_passed_on() {
    let bytes = to_bytes(&shared(LONG));
    let archived = access::<HipStr>(&bytes);
    let result: Result<HipStr, _> = rkyv::Deserialize::deserialize(
        archived,
        rkyv::rancor::Strategy::wrap(&mut Failing::default()),
    );
    assert!(result.is_err());
}
