//! The representation types are public and nameable, while their `Repr`
//! operations stay crate-internal.

use hipstr::enc::Str;
use hipstr::{Arc, HipBytes, HipStr, Small, Tiny, Wide};

#[test]
fn public_repr_types_are_nameable() {
    let _: Wide<'static, Arc> = Default::default();
    let _: Small<'static, Arc> = Default::default();
    let _: Tiny<Arc> = Default::default();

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
