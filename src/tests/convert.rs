//! `Hip::convert` and `Hip::try_convert`: every representation and backend,
//! every kind of value; contents always, buffer reuse where documented.

use alloc::string::String;
use alloc::vec::Vec;

use crate::backend::{Arc, Rc, Unique};
use crate::bytes::{HipBytes, SmallBytes, TinyBytes};
use crate::{HipCStr, HipStr, SmallStr, TinyCStr, TinyStr};

const LONG: &[u8] = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGH"; // 44 bytes

type W = HipBytes<'static, Arc>;
type S = SmallBytes<'static, Arc>;
type T = TinyBytes<Arc>;

/// Converts to the three representations of the same backend, checking the
/// contents; returns the data pointers of the results.
fn to_all<'a, R: crate::repr::ReprOps<'a, Backend = Arc>>(
    make: impl Fn() -> crate::Hip<crate::enc::Bytes, R>,
) -> [*const u8; 3] {
    let expected = make().bytes().to_vec();
    let w: HipBytes<'a, Arc> = make().convert();
    let s: SmallBytes<'a, Arc> = make().convert();
    let t: T = make().convert();
    assert_eq!(w.as_slice(), expected);
    assert_eq!(s.as_slice(), expected);
    assert_eq!(t.as_slice(), expected);
    [w.as_ptr(), s.as_ptr(), t.as_ptr()]
}

#[test]
fn inline_stays_inline() {
    let s: S = W::from(&b"abc"[..]).convert();
    let t: T = W::from(&b"abc"[..]).convert();
    let w: W = T::from(&b"abc"[..]).convert();
    assert!(s.is_inline() && t.is_inline() && w.is_inline());
    // a 15-byte inline 3-word value does not fit 1 word: heap
    let t: T = W::from(&LONG[..15]).convert();
    assert!(t.is_allocated());
    assert_eq!(t.as_slice(), &LONG[..15]);
}

#[test]
fn borrowed_kept_where_possible() {
    let w = W::borrowed(LONG);
    let s: S = w.clone().convert();
    assert!(s.is_borrowed());
    assert_eq!(s.as_ptr(), LONG.as_ptr());
    let back: W = s.convert();
    assert!(back.is_borrowed());
    assert_eq!(back.as_ptr(), LONG.as_ptr());
    let t: T = w.convert();
    assert!(t.is_allocated(), "a 1-word value never borrows");
    assert_eq!(t.as_slice(), LONG);
}

#[test]
fn thin_buffer_kept_everywhere() {
    for shared in [false, true] {
        let src = W::from(LONG);
        // a shared buffer is handed over too (one more reference)
        let keep = shared.then(|| src.clone());
        let p = src.as_ptr();
        let s: S = src.clone().convert();
        let t: T = src.convert();
        assert_eq!((s.as_ptr(), t.as_ptr()), (p, p));
        let w: W = t.convert();
        assert_eq!(w.as_ptr(), p);
        let w2: W = s.convert();
        assert_eq!(w2.as_ptr(), p);
        assert_eq!(w2.as_slice(), LONG);
        drop(keep);
    }
}

#[test]
fn small_and_tiny_round_trips() {
    let s = S::from(LONG);
    let p = s.as_ptr();
    let t: T = s.convert();
    assert_eq!(t.as_ptr(), p);
    let s: S = t.convert();
    assert_eq!(s.as_ptr(), p);
    assert_eq!(s.as_slice(), LONG);
}

#[test]
fn wide_prefix_views() {
    // unique: everyone keeps the buffer (1 word truncates it in place)
    let w = W::from(LONG).slice(0..30);
    let p = w.as_ptr();
    let [pw, ps, pt] = to_all(|| w.clone());
    assert_eq!((pw, ps), (p, p));
    // `w` itself is alive in the closure's captures: the 1-word target copies
    assert_ne!(pt, p);
    let t: T = w.convert();
    assert_eq!(t.as_ptr(), p, "unique prefix: truncated in place");
    assert_eq!(t.as_slice(), &LONG[..30]);
}

#[test]
fn wide_offset_views() {
    let base = W::from(LONG);
    let start = base.as_ptr();
    let w = base.slice(5..35);
    drop(base);
    // unique with an offset: moved to the start of the buffer, kept
    let s: S = w.clone().convert();
    // `w` still shares the buffer: copied
    assert_ne!(s.as_ptr(), start);
    assert_eq!(s.as_slice(), &LONG[5..35]);
    let t: T = w.convert();
    assert_eq!(t.as_ptr(), start, "unique: compacted in place");
    assert_eq!(t.as_slice(), &LONG[5..35]);
    let w = W::from(LONG).slice(5..35);
    let s: S = w.convert();
    assert_eq!(s.as_slice(), &LONG[5..35]);
}

#[test]
fn adopted_vectors() {
    let w = W::from(LONG.to_vec());
    let p = w.as_ptr();
    let again: W = w.clone().convert();
    assert_eq!(again.as_ptr(), p);
    drop(again);
    // the 2- and 1-word types do not adopt vectors
    let s: S = w.clone().convert();
    assert_ne!(s.as_ptr(), p);
    let t: T = w.convert();
    assert_ne!(t.as_ptr(), p);
    assert_eq!((s.as_slice(), t.as_slice()), (LONG, LONG));
}

#[test]
fn small_heap_prefix_to_tiny() {
    let mut s = S::from(LONG);
    s.truncate(30);
    let p = s.as_ptr();
    let kept = s.clone();
    let t: T = s.convert();
    assert_ne!(t.as_ptr(), p, "shared prefix: copied");
    assert_eq!(t.as_slice(), &LONG[..30]);
    let t: T = kept.convert();
    assert_eq!(t.as_ptr(), p, "unique prefix: truncated in place");
    assert_eq!(t.as_slice(), &LONG[..30]);
}

#[test]
fn backends() {
    // unique buffers change backend in place
    let w = W::from(LONG);
    let p = w.as_ptr();
    let local: HipBytes<'static, Rc> = w.convert();
    assert_eq!(local.as_ptr(), p);
    let unique: TinyBytes<Unique> = local.convert();
    assert_eq!(unique.as_ptr(), p);
    let back: SmallBytes<'static, Arc> = unique.convert();
    assert_eq!(back.as_ptr(), p);
    assert_eq!(back.as_slice(), LONG);

    // shared buffers are copied, both values stay valid
    let w = W::from(LONG);
    let keep = w.clone();
    let local: HipBytes<'static, Rc> = w.convert();
    assert_ne!(local.as_ptr(), keep.as_ptr());
    assert_eq!(local.as_slice(), keep.as_slice());
    drop(keep);

    // adopted vectors too
    let w = W::from(LONG.to_vec());
    let p = w.as_ptr();
    let local: HipBytes<'static, Rc> = w.convert();
    assert_eq!(local.as_ptr(), p);
    let vec = local.into_vec();
    assert_eq!(vec.as_ptr(), p, "still the adopted vector");

    // borrowed and inline values
    let b: SmallBytes<'static, Rc> = W::borrowed(LONG).convert();
    assert!(b.is_borrowed());
    let i: TinyBytes<Rc> = W::from(&b"ab"[..]).convert();
    assert!(i.is_inline());
}

#[test]
fn families() {
    // same bytes, same buffer
    let s = HipStr::from(String::from_utf8(LONG.to_vec()).unwrap());
    let p = s.as_ptr();
    let b: HipBytes<'static, Arc> = s.convert();
    assert_eq!(b.as_ptr(), p);
    let s: SmallStr = b.try_convert().unwrap();
    assert_ne!(s.as_ptr(), p, "a 2-word value does not adopt the vector");
    let p = s.as_ptr();
    let t: TinyStr = s.convert();
    assert_eq!(t.as_ptr(), p);

    // validation gives the value back
    let bad = W::from(&b"ok\xff"[..]);
    let error = bad.try_convert::<crate::enc::Str, crate::repr::Small<'static, Arc>>();
    let error = error.unwrap_err();
    assert_eq!(error.reason().valid_up_to(), 2);
    assert_eq!(error.into_source().as_slice(), b"ok\xff");
}

#[test]
fn c_strings() {
    // dropping the NUL: a shorter view, no copy
    let c = HipCStr::try_from(LONG).unwrap();
    let p = c.as_ptr();
    let b: HipBytes<'static, Arc> = c.convert();
    assert_eq!((b.as_ptr(), b.as_slice()), (p, LONG));

    // 1 word: truncated in place when unique, copied when shared
    let c = TinyCStr::try_from(LONG).unwrap();
    let p = c.as_ptr();
    let keep = c.clone();
    let shared: T = c.convert();
    assert_ne!(shared.as_ptr(), p);
    let unique: T = keep.convert();
    assert_eq!((unique.as_ptr(), unique.as_slice()), (p, LONG));

    // adding the NUL
    let c: HipCStr = HipStr::from("hello").try_convert().unwrap();
    assert_eq!(c.to_bytes_with_nul(), b"hello\0");
    let c: TinyCStr = W::from(LONG).try_convert().unwrap();
    assert_eq!(c.to_bytes(), LONG);
    let empty: HipCStr = HipStr::new().try_convert().unwrap();
    assert_eq!(empty.to_bytes_with_nul(), b"\0");
    let back: HipStr = empty.try_convert().unwrap();
    assert!(back.is_empty());

    // interior NUL
    let error = W::from(&b"a\0b"[..])
        .try_convert::<crate::enc::CStr, crate::repr::Wide<'static, Arc>>()
        .unwrap_err();
    assert_eq!(error.reason().nul_position(), 1);
    assert_eq!(error.into_source().as_slice(), b"a\0b");

    // C string to string: NUL dropped, then validated
    let c = HipCStr::try_from(&b"caf\xc3\xa9"[..]).unwrap();
    let s: TinyStr = c.try_convert().unwrap();
    assert_eq!(s, "café");
    let bad = HipCStr::try_from(&b"\xff"[..]).unwrap();
    assert!(
        bad.try_convert::<crate::enc::Str, crate::repr::Tiny<Arc>>()
            .is_err()
    );
}

#[cfg(feature = "std")]
#[test]
fn os_strings_and_paths() {
    use crate::{HipOsStr, TinyPath};

    let s = HipStr::from(String::from_utf8(LONG.to_vec()).unwrap());
    let p = s.as_ptr();
    let os: HipOsStr = s.convert();
    assert_eq!(os.as_encoded_bytes().as_ptr(), p);
    let path: TinyPath = os.convert();
    assert_eq!(path.as_os_str().as_encoded_bytes(), LONG);
    let back: HipStr = path.try_convert().unwrap();
    assert_eq!(back.as_bytes(), LONG);
    let os: Result<HipOsStr, _> = W::from(LONG).try_convert();
    assert!(os.is_ok());
}

#[test]
fn clones() {
    let w = W::from(LONG);
    let t: T = w.to_converted();
    assert_eq!(t.as_ptr(), w.as_ptr());
    let s: Result<SmallStr, _> = w.try_to_converted();
    assert_eq!(s.unwrap().as_bytes(), LONG);
    let v: Vec<u8> = w.into_vec();
    assert_eq!(v, LONG);
}

#[test]
fn generated_repr_impls() {
    // by value, generic over the family
    let w = HipStr::from(String::from_utf8(LONG.to_vec()).unwrap()).slice(0..40);
    let s: SmallStr = SmallStr::from(w.clone());
    assert_eq!(s.as_bytes(), &LONG[..40]);
    let t = TinyStr::from(s.clone());
    assert_eq!(t.as_ptr(), s.as_ptr());
    let back = HipStr::from(t.clone());
    assert_eq!(back.as_ptr(), t.as_ptr());
    let s2 = SmallStr::from(t);
    assert_eq!(s2.as_ptr(), back.as_ptr());
    let t2 = TinyStr::from(back);
    let w2 = HipStr::from(s2);
    assert_eq!(t2.as_ptr(), w2.as_ptr());

    // by reference, per family: shares the buffer
    let b = W::from(LONG);
    let s = S::from(&b);
    let t = T::from(&b);
    assert_eq!((s.as_ptr(), t.as_ptr()), (b.as_ptr(), b.as_ptr()));
    assert_eq!(W::from(&t).as_ptr(), b.as_ptr());
    assert_eq!(W::from(&s).as_ptr(), b.as_ptr());
    assert_eq!(T::from(&s).as_ptr(), b.as_ptr());
    assert_eq!(S::from(&t).as_ptr(), b.as_ptr());
    let c = HipCStr::try_from(LONG).unwrap();
    let tc = TinyCStr::from(&c);
    assert_eq!(tc.as_ptr(), c.as_ptr());
}

#[test]
fn generated_family_impls() {
    let s = HipStr::from(String::from_utf8(LONG.to_vec()).unwrap());
    // by reference: shares
    let b = HipBytes::<'static, Arc>::from(&s);
    assert_eq!(b.as_ptr(), s.as_ptr());
    let back = HipStr::try_from(&b).unwrap();
    assert_eq!(back.as_ptr(), s.as_ptr());
    let c = HipCStr::try_from(&s).unwrap();
    assert_eq!(c.to_bytes(), LONG);
    let e = HipCStr::try_from(&W::from(&b"a\0"[..])).unwrap_err();
    assert_eq!(e.reason().nul_position(), 1);
    let from_c = HipBytes::<'static, Arc>::from(&c);
    assert_eq!(from_c.as_slice(), LONG);
    let s2 = HipStr::try_from(c).unwrap();
    assert_eq!(s2.as_bytes(), LONG);
    let e = HipStr::try_from(&W::from(&b"\xff"[..])).unwrap_err();
    assert_eq!(e.into_source().as_slice(), b"\xff");
}

#[test]
fn std_types() {
    let v = LONG.to_vec();
    let b = W::from(&v);
    assert_eq!(b.as_slice(), LONG);
    let mut owned = String::from("hello");
    let s = HipStr::from(&mut *owned);
    assert_eq!(s, "hello");
    let s = HipStr::from(&owned);
    assert_eq!(s, "hello");
    let rc: alloc::rc::Rc<str> = "shared".into();
    assert_eq!(TinyStr::from(rc), "shared");
    let arc: alloc::sync::Arc<[u8]> = LONG.into();
    assert_eq!(S::from(arc).as_slice(), LONG);
    let cs = alloc::ffi::CString::new("c").unwrap();
    assert_eq!(HipCStr::from(&cs).to_bytes(), b"c");
}

#[test]
fn inline_bridges() {
    use crate::inline::{CapacityError, InlineBytes, InlineCStr, InlineStr};

    let i = InlineStr::<8>::inline("abc");
    assert_eq!(i.try_resize::<3>().unwrap(), "abc");
    assert_eq!(i.try_resize::<2>(), Err(CapacityError));
    assert_eq!(i.widen::<16>(), "abc");

    let b: InlineBytes<8> = i.convert();
    assert_eq!(b.as_slice(), b"abc");
    let s: InlineStr<8> = b.try_convert().unwrap();
    assert_eq!(s, "abc");
    let bad = InlineBytes::<8>::inline(b"\xff");
    let e = bad.try_convert::<crate::enc::Str>().unwrap_err();
    assert!(matches!(
        e.reason(),
        crate::convert::InlineConvertError::Invalid(_)
    ));
    assert_eq!(e.into_source().as_slice(), b"\xff");
    let c: InlineCStr<8> = s.try_convert().unwrap();
    assert_eq!(c.as_bytes_with_nul(), b"abc\0");
    let back: InlineBytes<8> = c.convert();
    assert_eq!(back.as_slice(), b"abc");
    let nul = InlineBytes::<8>::inline(b"a\0");
    assert!(matches!(
        nul.try_convert::<crate::enc::CStr>().unwrap_err().reason(),
        crate::convert::InlineConvertError::Invalid(_)
    ));

    // Hip <-> Inline
    let h = HipStr::from(String::from_utf8(LONG.to_vec()).unwrap());
    assert!(h.try_to_inline::<8>().is_none());
    let long: InlineStr<64> = h.try_to_inline().unwrap();
    assert_eq!(long.as_bytes(), LONG);
    assert!(SmallStr::try_from_inline(&long).is_none());
    assert_eq!(HipStr::from(long), h, "From goes to the heap");
    // the 1-word inline capacity: one byte less than a word
    const TINY: usize = size_of::<usize>() - 1;
    let t = TinyStr::from_inline(InlineStr::<TINY>::inline("abc"));
    assert!(t.is_inline());
    let w = HipStr::try_from_inline(&InlineStr::<23>::inline("x")).unwrap();
    assert!(w.is_inline());
    let c = HipCStr::try_from(&b"ab"[..]).unwrap();
    let ic: InlineCStr<3> = c.try_to_inline().unwrap();
    assert_eq!(ic.as_bytes_with_nul(), b"ab\0");
    assert!(c.try_to_inline::<2>().is_none(), "no room for the NUL");
    let back = TinyCStr::from_inline(ic);
    assert_eq!(back.to_bytes_with_nul(), b"ab\0");

    // by value: gives the value back
    let e = InlineStr::<4>::try_from(h.clone()).unwrap_err();
    assert_eq!(*e.as_source(), h);
    let ok = InlineStr::<4>::try_from(HipStr::from("abc")).unwrap();
    assert_eq!(ok, "abc");
}

#[test]
fn short_heap_values_go_inline() {
    // 10 bytes: heap in 1 word, inline in 3 words; the unique buffer is freed
    let t = T::from(&LONG[..10]);
    assert!(t.is_allocated());
    let w: W = t.convert();
    assert!(w.is_inline());
    assert_eq!(w.as_slice(), &LONG[..10]);
    // from a 2-word inline value
    let s = S::from(&b"abc"[..]);
    let w: W = s.clone().convert();
    let t: T = s.convert();
    assert!(w.is_inline() && t.is_inline());
}

#[test]
fn error_formatting() {
    use alloc::format;
    use core::error::Error;

    use crate::convert::{InlineConvertError, OsStrError};

    let e = HipStr::try_from(W::from(&b"\xff"[..])).unwrap_err();
    assert_eq!(format!("{e}"), format!("{}", e.reason()));
    assert!(format!("{e:?}").starts_with("ConvertError"));
    assert!(e.source().is_some());
    let (value, _) = e.clone().into_parts();
    assert_eq!(value.as_slice(), b"\xff");
    let mapped = e.clone().map_reason(|reason| reason.valid_up_to());
    assert_eq!(mapped.reason(), &0);
    assert_eq!(mapped.as_source().as_slice(), b"\xff");
    assert_eq!(e.clone().into_reason().valid_up_to(), 0);

    let nul = HipCStr::try_from(W::from(&b"a\0"[..])).unwrap_err();
    assert_eq!(format!("{nul}"), "interior NUL byte at position 1");

    let os = OsStrError { valid_up_to: 3 };
    assert_eq!(os.valid_up_to(), 3);
    assert_eq!(format!("{os}"), "not a valid OS string from position 3");

    let capacity = InlineConvertError::<OsStrError>::Capacity(crate::inline::CapacityError);
    assert_eq!(format!("{capacity}"), "insufficient capacity");
    assert!(capacity.source().is_some());
    let invalid = InlineConvertError::Invalid(os);
    assert_eq!(format!("{invalid}"), format!("{os}"));
    assert!(invalid.source().is_some());
}

#[test]
fn inline_capacity_for_the_nul() {
    use crate::inline::{InlineCStr, InlineStr};

    let full = InlineStr::<4>::inline("abcd");
    let error = full.try_convert::<crate::enc::CStr>().unwrap_err();
    assert!(matches!(
        error.reason(),
        crate::convert::InlineConvertError::Capacity(_)
    ));
    assert_eq!(*error.as_source(), full);
    let ok: InlineCStr<5> = full.widen::<5>().try_convert().unwrap();
    assert_eq!(ok.as_bytes_with_nul(), b"abcd\0");
}

#[test]
fn c_string_with_nul() {
    let c = HipCStr::try_from(&b"ab"[..]).unwrap();
    assert_eq!(c.into_bytes_with_nul().as_slice(), b"ab\0");
}

#[test]
fn shared_bytes_compare_equal_without_reading() {
    use core::cmp::Ordering;

    // a thin buffer (an adopted `String` would be copied by `SmallStr`)
    let a = HipStr::from(core::str::from_utf8(LONG).unwrap());
    let b = a.clone();
    let c = SmallStr::from(&a);
    assert_eq!(a.as_ptr(), c.as_ptr());
    assert_eq!(a.cmp(&b), Ordering::Equal);
    assert_eq!(a.partial_cmp(&c), Some(Ordering::Equal));
    assert!(a == c);
    // same pointer, different lengths: compared normally
    let prefix = a.slice(0..10);
    assert_eq!(prefix.partial_cmp(&a), Some(Ordering::Less));
    assert_eq!(prefix.cmp(&a.slice(0..10)), Ordering::Equal);

    #[cfg(feature = "std")]
    {
        let path: crate::HipPath = a.clone().convert();
        let os: crate::HipOsStr = path.to_converted();
        assert_eq!(path.as_os_str().as_encoded_bytes().as_ptr(), a.as_ptr());
        assert!(path == os && os == path);
    }
}

#[test]
fn splice_replacement_lengths() {
    let base: Vec<u8> = (0..100).collect();
    for n in [0, 3, 63, 64, 65, 200] {
        let with: Vec<u8> = (0..n).map(|i| i as u8 ^ 0xAA).collect();
        let mut expected = base.clone();
        let removed: Vec<u8> = expected.splice(10..20, with.iter().copied()).collect();
        let mut h = W::from(&base[..]);
        let got: Vec<u8> = h.splice(10..20, with.iter().copied()).collect();
        assert_eq!(got, removed, "removed, n = {n}");
        assert_eq!(h.as_slice(), &expected[..], "result, n = {n}");
    }
}

#[cfg(feature = "std")]
#[test]
fn splice_replacement_panics() {
    let mut h = W::from(LONG);
    let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
        let it = (0..100u8).map(|i| {
            if i == 70 {
                panic!("in the replacement")
            } else {
                i
            }
        });
        drop(h.splice(0..4, it));
    }));
    assert!(result.is_err());
    // the drained range is removed, the value stays valid
    assert_eq!(h.as_slice(), &LONG[4..]);
}

#[cfg(all(
    feature = "std",
    feature = "hip",
    feature = "small",
    feature = "tiny",
    feature = "bytes",
    feature = "str",
    feature = "cstr"
))]
mod shared_conversions {
    use std::sync::{Arc as StdArc, Barrier};
    use std::thread;

    use super::*;

    type LW = crate::LocalHipBytes<'static>;
    type LS = crate::LocalSmallBytes<'static>;
    type LT = crate::LocalTinyBytes;

    type StrW = crate::HipStr<'static>;
    type StrS = crate::SmallStr<'static>;
    type StrT = crate::TinyStr;
    type LStrW = crate::LocalHipStr<'static>;
    type LStrS = crate::LocalSmallStr<'static>;
    type LStrT = crate::LocalTinyStr;

    type CStrW = crate::HipCStr<'static>;
    type CStrS = crate::SmallCStr<'static>;
    type CStrT = crate::TinyCStr;
    type LCStrW = crate::LocalHipCStr<'static>;
    type LCStrS = crate::LocalSmallCStr<'static>;
    type LCStrT = crate::LocalTinyCStr;

    macro_rules! same_backend_shared {
        ($src:ty, $dst:ty) => {{
            let source = <$src>::from(LONG);
            assert!(source.is_allocated());
            let ptr = source.as_ptr();
            let keep = source.clone();
            let by_value: $dst = source.convert();
            assert_eq!(by_value.as_slice(), LONG);
            assert_eq!(
                by_value.as_ptr(),
                ptr,
                "by value: {} -> {}",
                stringify!($src),
                stringify!($dst)
            );
            assert_eq!(keep.as_slice(), LONG);

            let source = <$src>::from(LONG);
            assert!(source.is_allocated());
            let ptr = source.as_ptr();
            let keep = source.clone();
            let by_ref: $dst = (&source).to_converted();
            assert_eq!(by_ref.as_slice(), LONG);
            assert_eq!(
                by_ref.as_ptr(),
                ptr,
                "by ref: {} -> {}",
                stringify!($src),
                stringify!($dst)
            );
            assert_eq!(keep.as_slice(), LONG);
        }};
    }

    macro_rules! all_same_backend_shared {
        ($w:ty, $s:ty, $t:ty) => {
            same_backend_shared!($w, $w);
            same_backend_shared!($w, $s);
            same_backend_shared!($w, $t);
            same_backend_shared!($s, $w);
            same_backend_shared!($s, $s);
            same_backend_shared!($s, $t);
            same_backend_shared!($t, $w);
            same_backend_shared!($t, $s);
            same_backend_shared!($t, $t);
        };
    }

    #[test]
    fn shared_thin_buffer_same_backend_matrix() {
        all_same_backend_shared!(W, S, T);
        all_same_backend_shared!(LW, LS, LT);
    }

    macro_rules! cross_backend_shared {
        ($src:ty, $dst:ty) => {{
            let source = <$src>::from(LONG);
            assert!(source.is_allocated());
            let ptr = source.as_ptr();
            let keep = source.clone();
            let by_value: $dst = source.convert();
            assert_eq!(by_value.as_slice(), LONG);
            assert_ne!(
                by_value.as_ptr(),
                ptr,
                "shared cross-backend must copy: {} -> {}",
                stringify!($src),
                stringify!($dst)
            );
            assert_eq!(keep.as_slice(), LONG);

            let source = <$src>::from(LONG);
            let ptr = source.as_ptr();
            let keep = source.clone();
            let by_ref: $dst = (&source).to_converted();
            assert_eq!(by_ref.as_slice(), LONG);
            assert_ne!(
                by_ref.as_ptr(),
                ptr,
                "by ref shared cross-backend must copy: {} -> {}",
                stringify!($src),
                stringify!($dst)
            );
            assert_eq!(keep.as_slice(), LONG);
        }};
    }

    macro_rules! all_cross_backend_shared {
        ($sw:ty, $ss:ty, $st:ty => $dw:ty, $ds:ty, $dt:ty) => {
            cross_backend_shared!($sw, $dw);
            cross_backend_shared!($sw, $ds);
            cross_backend_shared!($sw, $dt);
            cross_backend_shared!($ss, $dw);
            cross_backend_shared!($ss, $ds);
            cross_backend_shared!($ss, $dt);
            cross_backend_shared!($st, $dw);
            cross_backend_shared!($st, $ds);
            cross_backend_shared!($st, $dt);
        };
    }

    #[test]
    fn shared_thin_buffer_cross_backend_matrix() {
        all_cross_backend_shared!(W, S, T => LW, LS, LT);
        all_cross_backend_shared!(LW, LS, LT => W, S, T);
    }

    macro_rules! shared_str_to_bytes {
        ($src:ty, $dst:ty) => {{
            let text = core::str::from_utf8(LONG).unwrap();
            let source = <$src>::from(text);
            assert!(source.is_allocated());
            let ptr = source.as_ptr();
            let keep = source.clone();
            let out: $dst = source.convert();
            assert_eq!(out.as_slice(), LONG);
            assert_eq!(out.as_ptr(), ptr);
            assert_eq!(keep.as_str(), text);

            let source = <$src>::from(text);
            let ptr = source.as_ptr();
            let keep = source.clone();
            let out: $dst = (&source).to_converted();
            assert_eq!(out.as_slice(), LONG);
            assert_eq!(out.as_ptr(), ptr);
            assert_eq!(keep.as_str(), text);
        }};
    }

    macro_rules! shared_bytes_to_str {
        ($src:ty, $dst:ty) => {{
            let text = core::str::from_utf8(LONG).unwrap();
            let source = <$src>::from(LONG);
            assert!(source.is_allocated());
            let ptr = source.as_ptr();
            let keep = source.clone();
            let out: Result<$dst, _> = source.try_convert();
            let out = out.unwrap();
            assert_eq!(out.as_str(), text);
            assert_eq!(out.as_ptr(), ptr);
            assert_eq!(keep.as_slice(), LONG);

            let source = <$src>::from(LONG);
            let ptr = source.as_ptr();
            let keep = source.clone();
            let out: Result<$dst, _> = (&source).try_to_converted();
            let out = out.unwrap();
            assert_eq!(out.as_str(), text);
            assert_eq!(out.as_ptr(), ptr);
            assert_eq!(keep.as_slice(), LONG);
        }};
    }

    macro_rules! all_family_matrix {
        ($sw:ty, $ss:ty, $st:ty; $bw:ty, $bs:ty, $bt:ty) => {
            shared_str_to_bytes!($sw, $bw);
            shared_str_to_bytes!($sw, $bs);
            shared_str_to_bytes!($sw, $bt);
            shared_str_to_bytes!($ss, $bw);
            shared_str_to_bytes!($ss, $bs);
            shared_str_to_bytes!($ss, $bt);
            shared_str_to_bytes!($st, $bw);
            shared_str_to_bytes!($st, $bs);
            shared_str_to_bytes!($st, $bt);
            shared_bytes_to_str!($bw, $sw);
            shared_bytes_to_str!($bw, $ss);
            shared_bytes_to_str!($bw, $st);
            shared_bytes_to_str!($bs, $sw);
            shared_bytes_to_str!($bs, $ss);
            shared_bytes_to_str!($bs, $st);
            shared_bytes_to_str!($bt, $sw);
            shared_bytes_to_str!($bt, $ss);
            shared_bytes_to_str!($bt, $st);
        };
    }

    #[test]
    fn shared_str_bytes_family_matrix() {
        all_family_matrix!(StrW, StrS, StrT; W, S, T);
        all_family_matrix!(LStrW, LStrS, LStrT; LW, LS, LT);
    }

    macro_rules! shared_cstr_to_bytes {
        ($src:ty, $dst:ty, $shares:expr) => {{
            let source = <$src>::try_from(LONG).unwrap();
            assert!(source.is_allocated());
            let ptr = source.as_ptr();
            let keep = source.clone();
            let out: $dst = (&source).to_converted();
            assert_eq!(out.as_slice(), LONG);
            assert_eq!(
                out.as_ptr() == ptr,
                $shares,
                "by ref: {} -> {}",
                stringify!($src),
                stringify!($dst)
            );
            assert_eq!(keep.as_bytes(), LONG);

            let out: $dst = source.convert();
            assert_eq!(out.as_slice(), LONG);
            assert_eq!(
                out.as_ptr() == ptr,
                $shares,
                "by value: {} -> {}",
                stringify!($src),
                stringify!($dst)
            );
            assert_eq!(keep.as_bytes(), LONG);
        }};
    }

    macro_rules! all_cstr_to_bytes {
        ($src:ty; $w:ty, $s:ty, $t:ty) => {
            shared_cstr_to_bytes!($src, $w, true);
            shared_cstr_to_bytes!($src, $s, true);
            shared_cstr_to_bytes!($src, $t, false);
        };
    }

    #[test]
    fn shared_cstr_drop_nul_matrix() {
        all_cstr_to_bytes!(CStrW; W, S, T);
        all_cstr_to_bytes!(CStrS; W, S, T);
        all_cstr_to_bytes!(CStrT; W, S, T);
        all_cstr_to_bytes!(LCStrW; LW, LS, LT);
        all_cstr_to_bytes!(LCStrS; LW, LS, LT);
        all_cstr_to_bytes!(LCStrT; LW, LS, LT);
    }

    macro_rules! shared_bytes_to_cstr {
        ($src:ty, $dst:ty) => {{
            let source = <$src>::from(LONG);
            assert!(source.is_allocated());
            let ptr = source.as_ptr();
            let keep = source.clone();
            let out: Result<$dst, _> = (&source).try_to_converted();
            let out = out.unwrap();
            assert_eq!(out.to_bytes(), LONG);
            assert_eq!(out.to_bytes_with_nul().len(), LONG.len() + 1);
            assert_eq!(&out.to_bytes_with_nul()[..LONG.len()], LONG);
            assert_eq!(*out.to_bytes_with_nul().last().unwrap(), 0);
            assert_ne!(
                out.as_ptr(),
                ptr,
                "adding the NUL copies a shared buffer: {} -> {}",
                stringify!($src),
                stringify!($dst)
            );
            assert_eq!(keep.as_slice(), LONG);

            let out: Result<$dst, _> = source.try_convert();
            let out = out.unwrap();
            assert_eq!(out.to_bytes(), LONG);
            assert_eq!(&out.to_bytes_with_nul()[..LONG.len()], LONG);
            assert_ne!(out.as_ptr(), ptr);
            assert_eq!(keep.as_slice(), LONG);
        }};
    }

    macro_rules! all_bytes_to_cstr {
        ($src:ty; $w:ty, $s:ty, $t:ty) => {
            shared_bytes_to_cstr!($src, $w);
            shared_bytes_to_cstr!($src, $s);
            shared_bytes_to_cstr!($src, $t);
        };
    }

    #[test]
    fn shared_add_nul_matrix() {
        all_bytes_to_cstr!(W; CStrW, CStrS, CStrT);
        all_bytes_to_cstr!(S; CStrW, CStrS, CStrT);
        all_bytes_to_cstr!(T; CStrW, CStrS, CStrT);
        all_bytes_to_cstr!(LW; LCStrW, LCStrS, LCStrT);
        all_bytes_to_cstr!(LS; LCStrW, LCStrS, LCStrT);
        all_bytes_to_cstr!(LT; LCStrW, LCStrS, LCStrT);
    }

    #[test]
    fn shared_partial_and_offset_views() {
        // shared prefix of a Thin heap (owner longer than the view)
        let base = W::from(LONG);
        let view = base.slice(0..30);
        let ptr = view.as_ptr();
        let keep = view.clone();
        let w: W = view.clone().convert();
        assert_eq!((w.as_ptr(), w.as_slice()), (ptr, &LONG[..30]));
        let s: S = view.clone().convert();
        assert_eq!((s.as_ptr(), s.as_slice()), (ptr, &LONG[..30]));
        let t: T = view.clone().convert();
        assert_ne!(t.as_ptr(), ptr, "partial shared view: Tiny copies");
        assert_eq!(t.as_slice(), &LONG[..30]);
        assert_eq!(keep.as_slice(), &LONG[..30]);
        drop(base);

        // shared offset view: only Wide can share a subslice not at the start
        let base = W::from(LONG);
        let view = base.slice(5..35);
        let ptr = view.as_ptr();
        let keep = view.clone();
        let w: W = view.clone().convert();
        assert_eq!((w.as_ptr(), w.as_slice()), (ptr, &LONG[5..35]));
        let s: S = view.clone().convert();
        assert_ne!(s.as_ptr(), ptr);
        assert_eq!(s.as_slice(), &LONG[5..35]);
        let t: T = view.clone().convert();
        assert_ne!(t.as_ptr(), ptr);
        assert_eq!(t.as_slice(), &LONG[5..35]);
        assert_eq!(keep.as_slice(), &LONG[5..35]);
        drop(base);

        // shared adopted vector: only Wide keeps it (Start 0 view)
        let base = W::from(LONG.to_vec());
        let view = base.slice(0..30);
        let ptr = view.as_ptr();
        let keep = view.clone();
        let w: W = view.clone().convert();
        assert_eq!((w.as_ptr(), w.as_slice()), (ptr, &LONG[..30]));
        let s: S = view.clone().convert();
        assert_ne!(s.as_ptr(), ptr);
        assert_eq!(s.as_slice(), &LONG[..30]);
        let t: T = view.clone().convert();
        assert_ne!(t.as_ptr(), ptr);
        assert_eq!(t.as_slice(), &LONG[..30]);
        assert_eq!(keep.as_slice(), &LONG[..30]);

        // shared adopted vector behind a C string: dropping the NUL is a view
        // change and keeps the Vec for Wide, while Small/Tiny copy
        let c = CStrW::from(alloc::ffi::CString::new(LONG).unwrap());
        let ptr = c.as_ptr();
        let keep = c.clone();
        let b: W = c.convert();
        assert_eq!((b.as_ptr(), b.as_slice()), (ptr, LONG));
        assert_eq!(keep.as_bytes(), LONG);
        let b2: W = (&keep).to_converted();
        assert_eq!((b2.as_ptr(), b2.as_slice()), (ptr, LONG));
    }

    #[cfg(all(feature = "osstr", feature = "path"))]
    #[test]
    fn shared_os_str_and_path_family_conversions() {
        let text = core::str::from_utf8(LONG).unwrap();
        macro_rules! chain {
            ($sw:ty, $osw:ty, $pw:ty, $bw:ty) => {{
                let source = <$sw>::from(text);
                assert!(source.is_allocated());
                let ptr = source.as_ptr();
                let keep = source.clone();
                let os: $osw = source.convert();
                assert_eq!(os.as_encoded_bytes(), LONG);
                assert_eq!(os.as_encoded_bytes().as_ptr(), ptr);
                assert_eq!(keep.as_str(), text);

                let path: $pw = (&os).to_converted();
                assert_eq!(path.as_os_str().as_encoded_bytes(), LONG);
                assert_eq!(path.as_os_str().as_encoded_bytes().as_ptr(), ptr);

                let bytes: $bw = path.convert();
                assert_eq!(bytes.as_slice(), LONG);
                assert_eq!(bytes.as_ptr(), ptr);
                assert_eq!(keep.as_str(), text);
            }};
        }
        chain!(StrW, crate::HipOsStr<'static>, crate::HipPath<'static>, W);
        chain!(
            StrS,
            crate::SmallOsStr<'static>,
            crate::SmallPath<'static>,
            S
        );
        chain!(StrT, crate::TinyOsStr, crate::TinyPath, T);
        chain!(
            LStrW,
            crate::LocalHipOsStr<'static>,
            crate::LocalHipPath<'static>,
            LW
        );
        chain!(
            LStrS,
            crate::LocalSmallOsStr<'static>,
            crate::LocalSmallPath<'static>,
            LS
        );
        chain!(LStrT, crate::LocalTinyOsStr, crate::LocalTinyPath, LT);
    }

    #[cfg(feature = "bstr")]
    #[test]
    fn shared_bstr_conversions() {
        macro_rules! bstr_pair {
            ($bytes:ty, $bstr:ty) => {{
                let source = <$bytes>::from(LONG);
                assert!(source.is_allocated());
                let ptr = source.as_ptr();
                let keep = source.clone();
                let bstr: $bstr = (&source).to_converted();
                assert_eq!(bstr.as_bytes(), LONG);
                assert_eq!(bstr.as_ptr(), ptr);
                assert_eq!(keep.as_slice(), LONG);

                let bytes: $bytes = bstr.convert();
                assert_eq!(bytes.as_slice(), LONG);
                assert_eq!(bytes.as_ptr(), ptr);
                assert_eq!(keep.as_slice(), LONG);
            }};
        }
        bstr_pair!(W, crate::HipBStr<'static>);
        bstr_pair!(S, crate::SmallBStr<'static>);
        bstr_pair!(T, crate::TinyBStr);
        bstr_pair!(LW, crate::LocalHipBStr<'static>);
        bstr_pair!(LS, crate::LocalSmallBStr<'static>);
        bstr_pair!(LT, crate::LocalTinyBStr);
    }

    macro_rules! shared_to_tiny_race {
        ($name:ident, $src:ty) => {
            #[test]
            fn $name() {
                let source = <$src>::from(LONG);
                let reader = source.clone();
                let barrier = StdArc::new(Barrier::new(2));
                let reader_barrier = StdArc::clone(&barrier);
                let handle = thread::spawn(move || {
                    reader_barrier.wait();
                    assert_eq!(reader.clone().into_vec(), LONG);
                    drop(reader);
                });
                barrier.wait();
                let tiny: T = (&source).to_converted();
                assert_eq!(tiny.as_slice(), LONG);
                handle.join().unwrap();
                assert_eq!(source.as_slice(), LONG);
            }
        };
    }

    // Only Wide and Small enter `Tiny::try_from_parts`; Tiny -> Tiny takes the
    // same-type fast path in `parts::convert` (covered by the matrix above).
    shared_to_tiny_race!(shared_wide_thin_to_tiny_race, W);
    shared_to_tiny_race!(shared_small_thin_to_tiny_race, S);

    #[test]
    fn shared_append_to_empty_tiny_race() {
        let mut source = W::from(LONG);
        let ptr = source.as_ptr();
        let reader = source.clone();
        let barrier = StdArc::new(Barrier::new(2));
        let reader_barrier = StdArc::clone(&barrier);
        let handle = thread::spawn(move || {
            reader_barrier.wait();
            assert_eq!(reader.clone().into_vec(), LONG);
            drop(reader);
        });
        barrier.wait();
        let mut target = T::default();
        target.append(&mut source);
        assert_eq!(target.as_slice(), LONG);
        assert_eq!(target.as_ptr(), ptr);
        assert!(source.is_empty());
        handle.join().unwrap();
        assert_eq!(target.as_slice(), LONG);
    }
}
