//! `rkyv` support (feature `rkyv`): the archived form of every value, with
//! its heap buffers written once and shared, as they are in memory.
//!
//! A heap buffer shared by several values (clones, slices, a string and its
//! bytes) is archived once, whole; each value archives a pointer to it and
//! the range of its own bytes. Deserializing with a pool (`rkyv::deserialize`
//! has one) rebuilds a single buffer and gives back each value as a view of
//! it, so the sharing survives the round trip as far as the target type can
//! hold it (only the 3-word types slice).
//!
//! The buffer is identified by its allocation, never by the address of a
//! value's first byte: two values that start at the same byte but differ in
//! length or family stay correct. Inline, borrowed and uniquely owned values
//! are written as their own copy (there is nothing to share).
//!
//! Serializing needs a serializer that tracks sharing, and deserializing one
//! that pools, like rkyv's `Rc`: the high-level API (`rkyv::to_bytes`,
//! `rkyv::deserialize`) has both. OS strings and paths are not archived:
//! their bytes are in the platform's encoding.
//!
//! # Examples
//!
//! ```
//! use hipstr::HipStr;
//! use rkyv::rancor::Error;
//!
//! let text = HipStr::from(String::from(
//!     "the first line, long enough for the heap\n\
//!      the second line, which is as long as the first",
//! ));
//! let lines: Vec<HipStr> = text.lines().collect(); // slices of `text`
//!
//! // the text is written once: each line points into it
//! let bytes = rkyv::to_bytes::<Error>(&(text.clone(), lines))?;
//! assert!(bytes.len() < 2 * text.len());
//!
//! let archived = rkyv::access::<rkyv::Archived<(HipStr, Vec<HipStr>)>, Error>(&bytes)?;
//! assert_eq!(archived.1[1], "the second line, which is as long as the first");
//!
//! // and read back as one buffer
//! let (text, lines) = rkyv::deserialize::<(HipStr, Vec<HipStr>), Error>(archived)?;
//! assert_eq!(lines[0].as_ptr(), text.as_ptr());
//! # Ok::<(), Error>(())
//! ```

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::any::Any;
use core::cmp::Ordering;
use core::ffi::CStr as StdCStr;
use core::marker::PhantomData;
use core::mem::ManuallyDrop;
use core::ops::Deref;
use core::{fmt, hash};

use rkyv::bytecheck::CheckBytes;
use rkyv::de::{ErasedPtr, Pooling, PoolingState};
use rkyv::munge::munge;
use rkyv::primitive::{ArchivedUsize, FixedUsize};
use rkyv::rancor::{Fallible, Source};
use rkyv::rc::{ArchivedRc, Flavor, RcResolver};
use rkyv::ser::sharing::{Sharing, SharingState};
use rkyv::ser::writer::{Writer, WriterExt};
use rkyv::validation::{ArchiveContext, SharedContext};
use rkyv::{Archive, Deserialize, Place, Portable, Serialize, SerializeUnsized};

use crate::backend::CounterOps as _;
use crate::enc::{self, Encoding};
use crate::hip::Hip;
use crate::inline::Inline;
#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
use crate::repr::{Repr, parts::Parts};

/// The archived form of a value of the encoding `E`, for every size and
/// backend (`HipStr`, `SmallStr`, `LocalTinyStr`, `InlineStr<N>`, … all
/// archive to `ArchivedHip<Str>`).
///
/// It points into a buffer that other archived values may share, and
/// dereferences to the borrowed form (`str`, `[u8]`, `CStr`, `BStr`).
#[repr(C)]
pub struct ArchivedHip<E> {
    /// The whole buffer, shared by every value archived from it.
    buf: ArchivedRc<[u8], HipFlavor>,
    /// The range of this value in `buf`.
    start: ArchivedUsize,
    len: ArchivedUsize,
    _encoding: PhantomData<E>,
}

/// Archived [`HipStr`] (and every other string type).
///
#[doc = hip_str!()]
#[cfg(feature = "str")]
pub type ArchivedHipStr = ArchivedHip<enc::Str>;
/// Archived [`HipBytes`] (and every other byte string type).
///
#[doc = hip_bytes!()]
#[cfg(feature = "bytes")]
pub type ArchivedHipBytes = ArchivedHip<enc::Bytes>;
/// Archived [`HipCStr`] (and every other C string type).
///
#[doc = hip_cstr!()]
#[cfg(feature = "cstr")]
pub type ArchivedHipCStr = ArchivedHip<enc::CStr>;
/// Archived [`HipBStr`] (and every other `bstr` type).
///
#[doc = hip_bstr!()]
#[cfg(feature = "bstr")]
pub type ArchivedHipBStr = ArchivedHip<enc::BStr>;

/// The flavor of the shared buffers: keeps them apart from rkyv's own `Rc`
/// and `Arc` in validation.
pub struct HipFlavor;

impl Flavor for HipFlavor {
    const ALLOW_CYCLES: bool = false;
}

// SAFETY: `repr(C)` of portable fields (the marker is zero-sized), no padding
// (a relative pointer of two `ArchivedUsize`-sized words, then two
// `ArchivedUsize`)
unsafe impl<E> Portable for ArchivedHip<E> {}

/// The encodings that can be archived, with the check of their bytes.
///
/// OS strings and paths are not archived: their bytes are in the platform's
/// encoding, which another platform may not read.
pub trait ArchiveEncoding: Encoding + sealed::Sealed {
    /// Whether `bytes` are a valid stored value (otherwise, why not).
    #[doc(hidden)]
    fn check(bytes: &[u8]) -> Result<(), &'static str>;
}

mod sealed {
    pub trait Sealed {}
}

#[cfg(feature = "bytes")]
impl sealed::Sealed for enc::Bytes {}
#[cfg(feature = "bytes")]
impl ArchiveEncoding for enc::Bytes {
    fn check(_: &[u8]) -> Result<(), &'static str> {
        Ok(())
    }
}

#[cfg(feature = "bstr")]
impl sealed::Sealed for enc::BStr {}
#[cfg(feature = "bstr")]
impl ArchiveEncoding for enc::BStr {
    fn check(_: &[u8]) -> Result<(), &'static str> {
        Ok(())
    }
}

#[cfg(feature = "str")]
impl sealed::Sealed for enc::Str {}
#[cfg(feature = "str")]
impl ArchiveEncoding for enc::Str {
    fn check(bytes: &[u8]) -> Result<(), &'static str> {
        core::str::from_utf8(bytes)
            .map(drop)
            .map_err(|_| "invalid UTF-8")
    }
}

#[cfg(feature = "cstr")]
impl sealed::Sealed for enc::CStr {}
#[cfg(feature = "cstr")]
impl ArchiveEncoding for enc::CStr {
    fn check(bytes: &[u8]) -> Result<(), &'static str> {
        StdCStr::from_bytes_with_nul(bytes)
            .map(drop)
            .map_err(|_| "not a C string: no NUL at the end, or one inside")
    }
}

/// Why a value cannot be archived, or an archive read.
#[derive(Debug)]
struct ArchiveError(&'static str);

impl fmt::Display for ArchiveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl core::error::Error for ArchiveError {}

impl<E: ArchiveEncoding> ArchivedHip<E> {
    /// The bytes of the shared buffer that are this value's (for C strings,
    /// with the NUL).
    #[inline]
    fn stored(&self) -> &[u8] {
        let start = self.start.to_native() as usize;
        let len = self.len.to_native() as usize;
        // in bounds in a validated archive (an unchecked one is the caller's
        // responsibility); the slice check stays, it is cheap
        &self.buf.get()[start..start + len]
    }

    /// The value in its borrowed form (`&str`, `&[u8]`, `&CStr`, `&BStr`).
    #[inline]
    #[must_use]
    pub fn as_inner(&self) -> &E::Slice {
        // SAFETY: the bytes were checked by `check_bytes` (or come from a
        // trusted archive)
        unsafe { E::from_bytes_unchecked(self.stored()) }
    }
}

#[cfg(feature = "str")]
impl ArchivedHip<enc::Str> {
    /// The string.
    #[inline]
    #[must_use]
    pub fn as_str(&self) -> &str {
        self.as_inner()
    }
}

#[cfg(feature = "bytes")]
impl ArchivedHip<enc::Bytes> {
    /// The bytes.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        self.as_inner()
    }
}

#[cfg(feature = "cstr")]
impl ArchivedHip<enc::CStr> {
    /// The C string.
    #[inline]
    #[must_use]
    pub fn as_c_str(&self) -> &StdCStr {
        self.as_inner()
    }
}

impl<E: ArchiveEncoding> Deref for ArchivedHip<E> {
    type Target = E::Slice;

    #[inline]
    fn deref(&self) -> &E::Slice {
        self.as_inner()
    }
}

impl<E: ArchiveEncoding> AsRef<E::Slice> for ArchivedHip<E> {
    #[inline]
    fn as_ref(&self) -> &E::Slice {
        self.as_inner()
    }
}

impl<E: ArchiveEncoding> fmt::Debug for ArchivedHip<E>
where
    E::Slice: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_inner(), f)
    }
}

impl<E: ArchiveEncoding> fmt::Display for ArchivedHip<E>
where
    E::Slice: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_inner(), f)
    }
}

impl<E: ArchiveEncoding> PartialEq for ArchivedHip<E>
where
    E::Slice: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.as_inner() == other.as_inner()
    }
}

impl<E: ArchiveEncoding> Eq for ArchivedHip<E> where E::Slice: Eq {}

impl<E: ArchiveEncoding> PartialOrd for ArchivedHip<E>
where
    E::Slice: Ord,
{
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<E: ArchiveEncoding> Ord for ArchivedHip<E>
where
    E::Slice: Ord,
{
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_inner().cmp(other.as_inner())
    }
}

impl<E: ArchiveEncoding> hash::Hash for ArchivedHip<E>
where
    E::Slice: hash::Hash,
{
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.as_inner().hash(state);
    }
}

/// Comparisons with the borrowed forms.
macro_rules! eq_slice {
    ($($feature:literal, $enc:ty, $slice:ty;)*) => {$(
        #[cfg(feature = $feature)]
        impl PartialEq<$slice> for ArchivedHip<$enc> {
            fn eq(&self, other: &$slice) -> bool {
                self.as_inner() == other
            }
        }

        #[cfg(feature = $feature)]
        impl PartialEq<&$slice> for ArchivedHip<$enc> {
            fn eq(&self, other: &&$slice) -> bool {
                self.as_inner() == *other
            }
        }
    )*};
}

eq_slice! {
    "str", enc::Str, str;
    "bytes", enc::Bytes, [u8];
    "cstr", enc::CStr, StdCStr;
    "bstr", enc::BStr, bstr::BStr;
}

#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
impl<'a, E: ArchiveEncoding, R: Repr<'a>> PartialEq<Hip<E, R>> for ArchivedHip<E>
where
    E::Slice: PartialEq,
{
    fn eq(&self, other: &Hip<E, R>) -> bool {
        self.as_inner() == other.as_inner()
    }
}

// SAFETY: checks every field, then that the range lies in the buffer and
// that its bytes are valid for `E`
unsafe impl<E, C> CheckBytes<C> for ArchivedHip<E>
where
    E: ArchiveEncoding,
    C: Fallible + ArchiveContext + SharedContext + ?Sized,
    C::Error: Source,
{
    unsafe fn check_bytes(value: *const Self, context: &mut C) -> Result<(), C::Error> {
        // SAFETY: `value` is aligned and points to `size_of::<Self>()`
        // readable bytes (contract of `check_bytes`), so does its field
        unsafe { ArchivedRc::<[u8], HipFlavor>::check_bytes(&raw const (*value).buf, context)? };
        // SAFETY: every field is valid (any bytes are a valid `ArchivedUsize`)
        let this = unsafe { &*value };
        let start = this.start.to_native() as usize;
        let end = start.saturating_add(this.len.to_native() as usize);
        let bytes = this
            .buf
            .get()
            .get(start..end)
            .ok_or("range outside its buffer");
        bytes
            .and_then(E::check)
            .map_err(|message| C::Error::new(ArchiveError(message)))
    }
}

/// Where a value's bytes come from: a heap buffer it shares, or its own.
enum Origin<'s> {
    /// `buf[start..start + len]` of a shared heap buffer.
    Shared {
        buf: &'s [u8],
        start: usize,
        len: usize,
    },
    /// Bytes no other value can refer to (inline, borrowed, unique).
    Own(&'s [u8]),
}

impl Origin<'_> {
    /// The bytes written to the archive.
    const fn written(&self) -> &[u8] {
        match self {
            Origin::Shared { buf, .. } => buf,
            Origin::Own(bytes) => bytes,
        }
    }

    /// The range of the value in the written bytes.
    const fn range(&self) -> (usize, usize) {
        match self {
            Origin::Shared { start, len, .. } => (*start, *len),
            Origin::Own(bytes) => (0, bytes.len()),
        }
    }
}

/// Where the bytes of `repr` come from.
#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
fn origin<'s, 'a, R: Repr<'a>>(repr: &'s R) -> Origin<'s> {
    let bytes = repr.as_slice();
    // SAFETY: `into_parts` only moves the fields of the value (the reference
    // it holds moves to the parts); the parts of this bitwise copy are never
    // dropped, so no counter changes and `repr` stays the only owner
    let parts = ManuallyDrop::new(unsafe { core::ptr::read(repr) }.into_parts());
    // a unique buffer has no other value to share it with
    let (ptr, len, start) = match &*parts {
        Parts::Thin(view) if !view.base.prefix().is_unique() => {
            (view.base.as_ptr(), view.base.len(), view.start)
        }
        #[cfg(feature = "hip")]
        Parts::Vec(view) if !view.owner.is_unique() => {
            (view.owner.as_slice().as_ptr(), view.owner.len(), view.start)
        }
        _ => return Origin::Own(bytes),
    };
    // SAFETY: the first `len` bytes of the buffer are initialized; the buffer
    // is shared, so no value writes to it, and `repr` keeps it alive for `'s`
    let buf = unsafe { core::slice::from_raw_parts(ptr, len) };
    Origin::Shared {
        buf,
        start,
        len: bytes.len(),
    }
}

/// The resolver of an [`ArchivedHip`]: where its buffer was written.
pub struct HipResolver {
    pos: usize,
}

/// Checks that the archive's pointers can hold `len`.
fn fits<E: Source>(len: usize) -> Result<(), E> {
    FixedUsize::try_from(len).map(drop).map_err(|_| {
        E::new(ArchiveError(
            "value too long for the archive's pointer width",
        ))
    })
}

/// Writes `bytes` and returns their position, unique among the archived
/// buffers (so that validation never takes two buffers for one).
fn write_bytes<S>(bytes: &[u8], serializer: &mut S) -> Result<usize, S::Error>
where
    S: Fallible + Writer + ?Sized,
    S::Error: Source,
    [u8]: SerializeUnsized<S>,
{
    let pos = fits(bytes.len()).and_then(|()| bytes.serialize_unsized(serializer))?;
    if serializer.pos() == pos {
        serializer.pad(1)?;
    }
    Ok(pos)
}

fn serialize_origin<S>(origin: &Origin<'_>, serializer: &mut S) -> Result<HipResolver, S::Error>
where
    S: Fallible + Writer + Sharing + ?Sized,
    S::Error: Source,
    [u8]: SerializeUnsized<S>,
{
    let pos = match *origin {
        Origin::Shared { buf, .. } => {
            // keyed by the buffer's first byte, which identifies the
            // allocation (a value's own first byte would not: values starting
            // at the same byte may differ in length or family)
            let key = buf.as_ptr() as usize;
            // otherwise `Started` (`Pending` means a cycle, and writing bytes
            // reaches no other value)
            if let SharingState::Finished(pos) = serializer.start_sharing(key) {
                pos
            } else {
                let pos = write_bytes(buf, serializer)?;
                serializer.finish_sharing(key, pos)?;
                pos
            }
        }
        Origin::Own(bytes) => write_bytes(bytes, serializer)?,
    };
    Ok(HipResolver { pos })
}

fn resolve_origin<E>(origin: &Origin<'_>, pos: usize, out: Place<ArchivedHip<E>>) {
    munge!(let ArchivedHip { buf, start, len, _encoding: _ } = out);
    ArchivedRc::resolve_from_ref(origin.written(), RcResolver::from_pos(pos), buf);
    let (value_start, value_len) = origin.range();
    // they fit: the range lies in the written bytes, checked by
    // `write_bytes` (`fits`)
    #[allow(clippy::cast_possible_truncation)]
    {
        start.write(ArchivedUsize::from_native(value_start as FixedUsize));
        len.write(ArchivedUsize::from_native(value_len as FixedUsize));
    }
}

#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
impl<'a, E: ArchiveEncoding, R: Repr<'a>> Archive for Hip<E, R> {
    type Archived = ArchivedHip<E>;
    type Resolver = HipResolver;

    fn resolve(&self, resolver: HipResolver, out: Place<ArchivedHip<E>>) {
        resolve_origin(&origin(self.repr()), resolver.pos, out);
    }
}

#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
impl<'a, E: ArchiveEncoding, R: Repr<'a>, S> Serialize<S> for Hip<E, R>
where
    S: Fallible + Writer + Sharing + ?Sized,
    S::Error: Source,
    [u8]: SerializeUnsized<S>,
{
    fn serialize(&self, serializer: &mut S) -> Result<HipResolver, S::Error> {
        serialize_origin(&origin(self.repr()), serializer)
    }
}

/// The buffers rebuilt from one archived buffer by a deserializer, as its
/// pool keeps them: one per target type (size and backend), behind `Any`.
type Pooled = Vec<Box<dyn Any>>;

/// Drops pooled buffers.
///
/// # Safety
///
/// `ptr` comes from `Box::<Pooled>::into_raw`, and is not used afterwards.
unsafe fn drop_pooled(ptr: ErasedPtr) {
    // SAFETY: precondition
    drop(unsafe { Box::from_raw(ptr.data_address().cast::<Pooled>()) });
}

/// The whole buffer `buf` as a value of `R`, built once per deserializer,
/// then shared.
#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
fn pooled<R, D>(buf: &[u8], deserializer: &mut D) -> Result<R, D::Error>
where
    R: Repr<'static> + 'static,
    D: Fallible + Pooling + ?Sized,
    D::Error: Source,
{
    // keyed by the archived buffer, which only `ArchivedRc<[u8], HipFlavor>`
    // points to in a validated archive (validation rejects an address seen
    // with two pointer types)
    let key = buf.as_ptr() as usize;
    // otherwise `Started` (`Pending` means a cycle, and reading bytes
    // reaches no other value)
    let PoolingState::Finished(ptr) = deserializer.start_pooling(key) else {
        let owner = R::from_slice(buf);
        let pooled: Box<Pooled> = Box::new(vec![Box::new(owner.clone())]);
        let ptr = ErasedPtr::new(Box::into_raw(pooled));
        // SAFETY: `drop_pooled` takes back the pointer it is given
        unsafe { deserializer.finish_pooling(key, ptr, drop_pooled)? };
        return Ok(owner);
    };
    // SAFETY: the pool holds what the first call gave it, a `Box<Pooled>`,
    // and lends it to no one else while this runs
    let pooled = unsafe { &mut *ptr.data_address().cast::<Pooled>() };
    if let Some(owner) = pooled.iter().find_map(|any| any.downcast_ref::<R>()) {
        return Ok(owner.clone());
    }
    // first value of this target type read from this buffer
    let owner = R::from_slice(buf);
    pooled.push(Box::new(owner.clone()));
    Ok(owner)
}

/// `start..start + len` of `owner`, sharing its buffer when `R` can hold
/// that view (copied otherwise, inline when it fits).
#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
fn view<R: Repr<'static>>(owner: &R, start: usize, len: usize) -> R {
    // the 3-word representation shares the tail, the others copy it
    let mut value = if start == 0 {
        owner.clone()
    } else {
        owner.split_tail(start)
    };
    if len < value.len() && !(len > 0 && value.shrink_view(len)) {
        value = R::from_slice(&value.as_slice()[..len]);
    }
    value.normalize();
    value
}

#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
impl<'a, E, R, D> Deserialize<Hip<E, R>, D> for ArchivedHip<E>
where
    E: ArchiveEncoding,
    R: Repr<'a>,
    D: Fallible + Pooling + ?Sized,
    D::Error: Source,
{
    fn deserialize(&self, deserializer: &mut D) -> Result<Hip<E, R>, D::Error> {
        let buf = self.buf.get();
        let stored = self.stored();
        let repr = if buf.len() <= R::INLINE_CAPACITY {
            // the whole buffer fits inline: nothing to share
            R::from_slice(stored)
        } else {
            let owner = pooled::<R::Owned, D>(buf, deserializer)?;
            let start = self.start.to_native() as usize;
            crate::repr::parts::from_owned::<R>(view(&owner, start, stored.len()))
        };
        // SAFETY: bytes of a valid `E` value (checked by `check_bytes`, or a
        // trusted archive)
        Ok(unsafe { Hip::from_repr(repr) })
    }
}

impl<E: ArchiveEncoding, const N: usize> Archive for Inline<E, N> {
    type Archived = ArchivedHip<E>;
    type Resolver = HipResolver;

    fn resolve(&self, resolver: HipResolver, out: Place<ArchivedHip<E>>) {
        resolve_origin(&Origin::Own(self.stored()), resolver.pos, out);
    }
}

impl<E: ArchiveEncoding, const N: usize, S> Serialize<S> for Inline<E, N>
where
    S: Fallible + Writer + Sharing + ?Sized,
    S::Error: Source,
    [u8]: SerializeUnsized<S>,
{
    fn serialize(&self, serializer: &mut S) -> Result<HipResolver, S::Error> {
        serialize_origin(&Origin::Own(self.stored()), serializer)
    }
}

impl<E: ArchiveEncoding, const N: usize, D> Deserialize<Inline<E, N>, D> for ArchivedHip<E>
where
    D: Fallible + ?Sized,
    D::Error: Source,
{
    fn deserialize(&self, _: &mut D) -> Result<Inline<E, N>, D::Error> {
        // SAFETY: bytes of a valid `E` value (as above)
        let inline = unsafe { Inline::try_from_bytes(self.stored()) };
        inline.ok_or_else(|| D::Error::new(crate::inline::CapacityError))
    }
}

#[cfg(all(
    test,
    feature = "hip",
    feature = "small",
    feature = "tiny",
    feature = "str",
    feature = "bytes",
    feature = "cstr"
))]
mod tests;
