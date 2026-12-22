//! The representation types are public and nameable, while their `Repr`
//! operations stay crate-internal.

#![cfg(all(
    feature = "bytes",
    feature = "str",
    feature = "hip",
    feature = "small",
    feature = "tiny",
    target_has_atomic = "ptr"
))]

use hipstr::enc::{Bytes, Str};
use hipstr::{Arc, HipBytes, HipStr, Small, Tiny, Wide};

#[test]
fn public_repr_types_are_nameable() {
    let _: Wide<'static, Arc> = Wide::default();
    let _: Small<'static, Arc> = Small::default();
    let _: Tiny<Arc> = Tiny::default();

    let mut s: HipStr<'static> = HipStr::from("a string long enough to live on the heap");
    let mut m: hipstr::HipMut<'_, '_, Str, Wide<'_, Arc>> = s.mutate();
    m.push('!');
    drop(m);
    assert!(s.ends_with('!'));

    let bytes: HipBytes<'static> = HipBytes::from(b"\xff".as_slice());
    let err: hipstr::str::FromUtf8Error<Wide<'static, Arc>> = HipStr::from_utf8(bytes).unwrap_err();
    assert_eq!(err.as_bytes(), b"\xff");

    let s2: HipStr<'static> = HipStr::from("a string long enough for an error");
    let err: hipstr::slice::SliceError<'_, Str, Wide<'static, Arc>> =
        s2.try_slice(0..100).unwrap_err();
    assert_eq!(err.as_source(), &s2);
}

/// Public iterator and guard types are nameable outside the crate.
#[allow(
    dead_code,
    clippy::too_many_arguments,
    clippy::type_complexity,
    reason = "a signature that names every type, never called"
)]
fn public_iterator_types_are_nameable<'g, 'h, 'a>(
    _bytes_drain: Option<hipstr::bytes::Drain<'g, 'a, Bytes, Wide<'a, Arc>>>,
    _bytes_drain_mut: Option<hipstr::bytes::DrainMut<'g, 'h, 'a, Bytes, Wide<'a, Arc>>>,
    _bytes_splice: Option<
        hipstr::bytes::Splice<'g, 'a, Bytes, Wide<'a, Arc>, core::iter::Empty<u8>>,
    >,
    _bytes_splice_mut: Option<
        hipstr::bytes::SpliceMut<'g, 'h, 'a, Bytes, Wide<'a, Arc>, core::iter::Empty<u8>>,
    >,
    _bytes_extract: Option<
        hipstr::bytes::ExtractIf<'g, 'a, Bytes, Wide<'a, Arc>, fn(&mut u8) -> bool>,
    >,
    _bytes_extract_mut: Option<
        hipstr::bytes::ExtractIfMut<'g, 'h, 'a, Bytes, Wide<'a, Arc>, fn(&mut u8) -> bool>,
    >,
    _bytes_iter: Option<hipstr::bytes::IntoIter<Bytes, Wide<'static, Arc>>>,
    _str_drain: Option<hipstr::str::Drain<'g, 'a, Wide<'a, Arc>>>,
    _str_drain_mut: Option<hipstr::str::DrainMut<'g, 'h, 'a, Wide<'a, Arc>>>,
) {
}
