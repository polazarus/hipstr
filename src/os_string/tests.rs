#![allow(
    clippy::many_single_char_names,
    reason = "test idioms: one letter per value under test"
)]

use alloc::format;
use alloc::string::String;
use core::ops::Range;
use std::collections::HashSet;
use std::ffi::OsStr;
use std::sync::LazyLock;

use crate::HipOsStr;

type H<'borrow> = HipOsStr<'borrow>;
static EMPTY_SLICE: LazyLock<&OsStr> = LazyLock::new(|| OsStr::new(""));
const A: &str = "A";

const INLINE_CAPACITY: usize = HipOsStr::inline_capacity();

/// `to_ascii_lowercase`/`to_ascii_uppercase` must agree with `OsStr`'s: same
/// bytes, and no mutation of the source.
#[test]
fn test_to_ascii_case() {
    use alloc::format;
    use std::ffi::OsStr;

    use crate::{HipOsStr, SmallOsStr, TinyOsStr};

    let long = format!("{}-Art/ÉXAMPLE-{}", "a/long/os/string/", "x".repeat(40));
    let samples: [&str; 6] = ["", "abc", "Art/ÉXAMPLE", "aBc-123_é", "ÀÉÎ", &long];

    macro_rules! check {
        ($ty:ty) => {
            for base in samples {
                let os = OsStr::new(base);
                let source = <$ty>::from(base);

                let lower = source.to_ascii_lowercase();
                assert_eq!(
                    lower.as_os_str(),
                    os.to_ascii_lowercase().as_os_str(),
                    "{} lower on {base:?}",
                    stringify!($ty)
                );

                let upper = source.to_ascii_uppercase();
                assert_eq!(
                    upper.as_os_str(),
                    os.to_ascii_uppercase().as_os_str(),
                    "{} upper on {base:?}",
                    stringify!($ty)
                );

                // the source is untouched
                assert_eq!(source.as_os_str(), os, "{} source", stringify!($ty));
            }
        };
    }
    check!(HipOsStr);
    check!(SmallOsStr);
    check!(TinyOsStr);

    // non-ASCII bytes are left alone (the platform encoding is preserved)
    let s = HipOsStr::from("aéz");
    assert_eq!(s.to_ascii_uppercase(), "AéZ");
    assert_eq!(s.to_ascii_lowercase(), "aéz");
    assert_eq!(s.to_ascii_uppercase().to_ascii_lowercase(), s, "round trip");

    // a shared value is copied rather than changed in place
    let shared = HipOsStr::from(long.as_str());
    let copy = shared.clone();
    let upper = copy.to_ascii_uppercase();
    assert_eq!(
        shared,
        HipOsStr::from(long.as_str()),
        "the clone is untouched"
    );
    assert_ne!(upper, shared);
}

#[test]
fn test_deref() {
    let h = HipOsStr::borrowed("test");
    let _: &OsStr = &h;
}

#[test]
fn test_new_default() {
    let new = HipOsStr::new();
    assert_eq!(new, OsStr::new(""));
    assert!(new.is_empty());

    let new = HipOsStr::default();
    assert_eq!(new, OsStr::new(""));
    assert!(new.is_empty());
}

#[test]
fn test_with_capacity() {
    let h = H::with_capacity(0);
    assert_eq!(h, *EMPTY_SLICE);
    assert!(h.is_empty());
    assert_eq!(h.capacity(), INLINE_CAPACITY);

    let mut h = H::with_capacity(42);
    let p = h.as_ptr();
    assert_eq!(h, *EMPTY_SLICE);
    assert!(h.is_empty());
    assert!(h.capacity() >= 42); // rounded up to fill the allocation
    for _ in 0..42 {
        h.push(A);
    }
    assert_eq!(h.len(), 42);
    assert_eq!(h, OsStr::new(&A.repeat(42)));
    assert_eq!(h.as_ptr(), p);
}

#[test]
#[cfg(feature = "std")]
fn test_borrow_and_hash() {
    let mut set = HashSet::new();
    set.insert(HipOsStr::from("a"));
    set.insert(HipOsStr::from("b"));

    assert!(set.contains::<OsStr>("a".as_ref()));
    assert!(!set.contains::<OsStr>("c".as_ref()));
}

#[test]
fn test_fmt() {
    let source: &OsStr = "Rust \u{1F980}".as_ref();
    let a = HipOsStr::borrowed(source);
    assert_eq!(format!("{a:?}"), format!("{source:?}"));
}

#[test]
fn test_from_string() {
    let s = "A".repeat(42);
    let hs = HipOsStr::from(s.clone());
    assert!(!hs.is_borrowed());
    assert!(!hs.is_inline());
    assert!(hs.is_allocated());
    assert_eq!(hs.len(), 42);
    assert_eq!(hs.as_os_str(), s.as_str());
}

#[test]
fn test_borrowed() {
    let s = "0123456789";
    let string = HipOsStr::borrowed(s);
    assert!(string.is_borrowed());
    assert!(!string.is_inline());
    assert_eq!(string.len(), s.len());
    assert_eq!(string.as_os_str(), s);
    assert_eq!(string.as_ptr(), s.as_ptr());
}

#[test]
fn test_from_static() {
    const fn is_static_type<T: 'static>(_: &T) {}

    let s = "abcdefghijklmnopqrstuvwxyz";
    let string = HipOsStr::from_static(s);

    // compiler check
    is_static_type(&string);

    assert!(string.is_borrowed());
    assert!(!string.is_inline());
    assert!(!string.is_allocated());
    assert_eq!(string.len(), s.len());
    assert_eq!(string.as_os_str(), s);
    assert_eq!(string.as_ptr(), s.as_ptr());
}

#[test]
fn test_from_slice() {
    static V: &[u8] = &[b'a'; 1024];
    let s = core::str::from_utf8(V).unwrap();

    for size in [0, 1, INLINE_CAPACITY, INLINE_CAPACITY + 1, 256, 1024] {
        let string = HipOsStr::from(&s[..size]);
        assert_eq!(size <= INLINE_CAPACITY, string.is_inline());
        assert_eq!(size > INLINE_CAPACITY, string.is_allocated());
        assert_eq!(string.len(), size);
    }
}

#[test]
fn test_as_slice() {
    // static
    {
        let a = HipOsStr::borrowed("abc");
        assert!(a.is_borrowed());
        assert!(!a.is_inline());
        assert!(!a.is_allocated());
        assert_eq!(a.as_os_str(), "abc");
    }
    // inline
    {
        let a = HipOsStr::from("abc");
        assert!(!a.is_borrowed());
        assert!(a.is_inline());
        assert!(!a.is_allocated());
        assert_eq!(a.as_os_str(), "abc");
    }
    // allocated
    {
        let s = "A".repeat(42);
        let a = HipOsStr::from(s.as_str());
        assert!(!a.is_borrowed());
        assert!(!a.is_inline());
        assert!(a.is_allocated());
        assert_eq!(a.as_os_str(), s.as_str());
    }
}

#[test]
fn test_clone() {
    // static
    {
        let s: &'static str = "abc";
        let a = HipOsStr::borrowed(s);
        assert!(a.is_borrowed());
        let b = a.clone();
        drop(a);
        assert_eq!(b.as_os_str(), "abc");
        assert_eq!(s.as_ptr(), b.as_ptr());
    }

    // inline
    {
        let a = HipOsStr::from("abc");
        assert!(a.is_inline());
        let b = a.clone();
        drop(a);
        assert_eq!(b.as_os_str(), "abc");
    }

    // allocated
    {
        let s = "a".repeat(42);
        let p = s.as_ptr();
        let a = HipOsStr::from(s);
        assert!(a.is_allocated());
        let b = a.clone();
        drop(a);
        assert_eq!(b.as_os_str(), "a".repeat(42).as_str());
        assert_eq!(b.as_ptr(), p);
    }
}

#[test]
fn test_into_borrowed() {
    // borrowed
    let a = HipOsStr::borrowed("abc");
    assert_eq!(a.into_borrowed(), Ok("abc".as_ref()));

    // inline
    let a = HipOsStr::from("abc");
    let b = a.clone();
    assert_eq!(a.into_borrowed(), Err(b));

    // heap
    let a = HipOsStr::from("a".repeat(42).as_str());
    let b = a.clone();
    assert_eq!(a.into_borrowed(), Err(b));
}

#[test]
fn test_as_borrowed() {
    let abc: &'static OsStr = OsStr::new("abc");
    let medium: &'static OsStr = OsStr::new("abcdefghijklmnopqrstuvwxyz");

    // borrowed
    let a = H::borrowed(abc);
    let b = a.as_borrowed().unwrap();
    assert_eq!(b, abc);
    assert!(core::ptr::eq(b, abc));

    // inline
    let a = H::from(abc);
    assert_eq!(a.as_borrowed(), None);

    // heap
    let a = H::from(medium);
    assert_eq!(a.as_borrowed(), None);
}

#[test]
#[cfg(feature = "bytes")]
fn test_into_bytes() {
    let s = HipOsStr::from("A".repeat(42));
    let bytes = crate::HipBytes::from(s);
    assert_eq!(bytes.len(), 42);
    assert_eq!(bytes.as_slice(), [b'A'; 42]);
}

#[test]
fn test_capacity() {
    let a = HipOsStr::borrowed("abc");
    assert_eq!(a.capacity(), a.len());

    let a = HipOsStr::from("abc");
    assert_eq!(a.capacity(), HipOsStr::inline_capacity());

    let mut v = String::with_capacity(42);
    for _ in 0..10 {
        v.push_str("abc");
    }
    let a = HipOsStr::from(v);
    assert_eq!(a.capacity(), 42);
}

#[test]
fn test_mutate_debug() {
    let mut a = HipOsStr::borrowed("abc");
    let debug = format!("{a:?}");
    let r = a.mutate();
    assert_eq!(format!("{r:?}"), debug);
}

#[test]
fn test_mutate_borrowed() {
    let mut a = HipOsStr::borrowed("abc");
    assert!(a.is_borrowed());
    {
        let mut r = a.mutate();
        assert_eq!(&*r, "abc");
        r.push("def");
    }
    assert!(!a.is_borrowed());
    assert_eq!(a, OsStr::new("abcdef"));
}

#[test]
fn test_mutate_inline() {
    let mut a = HipOsStr::from("abc");
    assert!(a.is_inline());
    a.mutate().push("def");
    assert_eq!(a, OsStr::new("abcdef"));
}

#[test]
fn test_mutate_allocated() {
    {
        // allocated, unique with enough capacity
        let mut v = String::with_capacity(42);
        v.push_str("abcdefghijklmnopqrstuvwxyz");
        let p = v.as_ptr();
        let mut a = HipOsStr::from(v);
        assert!(a.is_allocated());
        a.mutate().push("0123456789");
        assert!(a.is_allocated());
        assert_eq!(a, OsStr::new("abcdefghijklmnopqrstuvwxyz0123456789"));
        assert_eq!(a.as_ptr(), p);
    }

    {
        // allocated, shared
        let mut v = String::with_capacity(42);
        v.push_str("abcdefghijklmnopqrstuvwxyz");
        let mut a = HipOsStr::from(v);
        assert!(a.is_allocated());
        let b = a.clone();
        a.mutate().push("0123456789");
        assert!(a.is_allocated());
        assert_eq!(a, OsStr::new("abcdefghijklmnopqrstuvwxyz0123456789"),);
        assert_eq!(b, OsStr::new("abcdefghijklmnopqrstuvwxyz"));
        assert_ne!(a.as_ptr(), b.as_ptr());
    }
}

#[test]
fn test_push() {
    let mut a = HipOsStr::from("abc");
    a.push("def");
    assert_eq!(a, OsStr::new("abcdef"));
}

#[test]
fn test_to_owned() {
    let b = "abc";
    let h = HipOsStr::from(b);
    assert!(h.is_inline());
    let h = h.into_owned();
    assert!(h.is_inline());

    let r = "*".repeat(42);

    let v = r.clone();
    let a = HipOsStr::borrowed(&v[0..2]);
    let a = a.into_owned();
    drop(v);
    assert_eq!(a, OsStr::new(&r[0..2]));

    let v = r;
    let a = HipOsStr::from(&v[..]);
    drop(v);
    let p = a.as_ptr();
    let a = a.into_owned();
    assert_eq!(a.as_ptr(), p);
}

#[test]
fn test_into_str() {
    let s = "*".repeat(42);
    let ho = HipOsStr::from(s);
    assert!(ho.is_allocated());
    let hs = crate::HipStr::try_from(ho.clone()).unwrap();
    assert!(core::ptr::eq(ho.as_os_str(), OsStr::new(hs.as_str())));

    #[cfg(windows)]
    {
        use std::ffi::OsString;
        use std::os::windows::ffi::OsStringExt;
        let shorts = [u16::from(b'a'), u16::from(b'b'), u16::from(b'c'), 0xD800];
        let source = OsString::from_wide(&shorts);
        let ho = HipOsStr::from(source);
        let err = crate::HipStr::try_from(ho).unwrap_err();
        assert_eq!(err.reason().valid_up_to(), 3);
        assert_eq!(err.into_source().as_os_str(), OsString::from_wide(&shorts));
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bytes = b"abc\x80";
        let ho = HipOsStr::from(OsStr::from_bytes(bytes));
        let err = crate::HipStr::try_from(ho).unwrap_err();
        assert_eq!(err.reason().valid_up_to(), 3);
        assert_eq!(err.into_source().as_encoded_bytes(), bytes);
    }
}

#[test]
fn test_to_str() {
    let s = "*".repeat(42);
    let ho = HipOsStr::from(s);
    assert!(ho.is_allocated());
    let hs = ho.to_str().unwrap();
    assert!(core::ptr::eq(ho.as_os_str(), OsStr::new(hs)));

    #[cfg(windows)]
    {
        use std::ffi::OsString;
        use std::os::windows::ffi::OsStringExt;
        let shorts = [u16::from(b'a'), u16::from(b'b'), u16::from(b'c'), 0xD800];
        let source = OsString::from_wide(&shorts);
        let ho = HipOsStr::from(source);
        assert!(ho.to_str().is_none());
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bytes = b"abc\x80";
        let ho = HipOsStr::from(OsStr::from_bytes(bytes));
        assert!(ho.to_str().is_none());
    }
}

#[test]
fn test_to_str_lossy() {
    let s = "*".repeat(42);
    let ho = HipOsStr::from(s);
    assert!(ho.is_allocated());
    let hs = ho.to_str_lossy();
    assert!(core::ptr::eq(ho.as_os_str(), OsStr::new(hs.as_str())));

    #[cfg(windows)]
    {
        use std::ffi::OsString;
        use std::os::windows::ffi::OsStringExt;
        let shorts = [u16::from(b'a'), u16::from(b'b'), u16::from(b'c'), 0xD800];
        let source = OsString::from_wide(&shorts);
        let ho = HipOsStr::from(source);
        let hs = ho.to_str_lossy();
        assert_eq!(hs, "abc�");
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bytes = b"abc\x80";
        let ho = HipOsStr::from(OsStr::from_bytes(bytes));
        let hs = ho.to_str_lossy();
        assert_eq!(hs, "abc�");
    }
}

/// Gets an `OsStr` slice out of a `HipOsStr`.
///
/// # Safety
///
/// The range must be at "os char" boundary.
unsafe fn sl<'a>(h: &'a HipOsStr, r: Range<usize>) -> &'a OsStr {
    // SAFETY: at boundaries (precondition)
    unsafe { OsStr::from_encoded_bytes_unchecked(&h.as_encoded_bytes()[r]) }
}

#[test]
fn test_slice_ref_unchecked() {
    let s = String::from("abc");
    let a = HipOsStr::borrowed(s.as_str());

    // SAFETY: a slice of `a` itself
    unsafe {
        assert_eq!(a.slice_ref_unchecked(sl(&a, 0..1)).as_encoded_bytes(), b"a");
        assert_eq!(a.slice_ref_unchecked(sl(&a, 0..0)).as_encoded_bytes(), b"");
        assert_eq!(a.slice_ref_unchecked(sl(&a, 3..3)).as_encoded_bytes(), b"");
    }

    let a = HipOsStr::from(s.as_str());

    // SAFETY: a slice of `a` itself
    unsafe {
        assert_eq!(a.slice_ref_unchecked(sl(&a, 0..1)).as_encoded_bytes(), b"a");
        assert_eq!(a.slice_ref_unchecked(sl(&a, 0..0)).as_encoded_bytes(), b"");
        assert_eq!(a.slice_ref_unchecked(sl(&a, 3..3)).as_encoded_bytes(), b"");
    }

    let s = "*".repeat(42);
    let a = HipOsStr::from(s);

    // SAFETY: a slice of `a` itself
    unsafe {
        assert_eq!(a.slice_ref_unchecked(sl(&a, 0..1)).as_encoded_bytes(), b"*");
        assert_eq!(a.slice_ref_unchecked(sl(&a, 0..41)).as_ptr(), a.as_ptr());
        assert_eq!(a.slice_ref_unchecked(sl(&a, 0..0)).as_encoded_bytes(), b"");
        assert_eq!(a.slice_ref_unchecked(sl(&a, 3..3)).as_encoded_bytes(), b"");
    }
}

#[test]
fn test_try_slice_ref() {
    let s = String::from("abc");
    let a = HipOsStr::borrowed(s.as_str());

    assert_eq!(
        // SAFETY: ASCII content: every index is a boundary
        a.try_slice_ref(unsafe { sl(&a, 0..1) })
            .unwrap()
            .as_encoded_bytes(),
        b"a"
    );
    assert_eq!(
        // SAFETY: ASCII content: every index is a boundary
        a.try_slice_ref(unsafe { sl(&a, 0..0) })
            .unwrap()
            .as_encoded_bytes(),
        b""
    );
    assert_eq!(
        // SAFETY: ASCII content: every index is a boundary
        a.try_slice_ref(unsafe { sl(&a, 3..3) })
            .unwrap()
            .as_encoded_bytes(),
        b""
    );

    assert!(a.try_slice_ref(OsStr::new("abc")).is_none());
    assert!(a.try_slice_ref(OsStr::new("")).is_none());

    let b = HipOsStr::borrowed(&s[0..2]);
    assert!(b.try_slice_ref(s[1..3].as_ref()).is_none());
}

#[test]
fn test_slice_ref() {
    let s = String::from("abc");
    let a = HipOsStr::borrowed(&s);

    assert_eq!(
        // SAFETY: ASCII content: every index is a boundary
        a.slice_ref(unsafe { sl(&a, 0..1) }).as_encoded_bytes(),
        b"a"
    );
    // SAFETY: ASCII content: every index is a boundary
    assert_eq!(a.slice_ref(unsafe { sl(&a, 0..0) }).as_encoded_bytes(), b"");
    // SAFETY: ASCII content: every index is a boundary
    assert_eq!(a.slice_ref(unsafe { sl(&a, 3..3) }).as_encoded_bytes(), b"");
}

#[test]
#[should_panic(expected = "slice reference not inside the value")]
fn test_slice_ref_panic() {
    let s = String::from("abc");
    let a = HipOsStr::borrowed(&s);
    let _ = a.slice_ref("abc".as_ref());
}

#[test]
fn test_shrink_to_fit() {
    let mut h = H::with_capacity(INLINE_CAPACITY + 1);
    h.shrink_to_fit();
    assert_eq!(h.capacity(), INLINE_CAPACITY);

    let mut h = H::from("abc");
    h.shrink_to_fit();
    assert_eq!(h.capacity(), INLINE_CAPACITY);

    let mut h = H::from_static("abc");
    h.shrink_to_fit();
    assert_eq!(h.capacity(), 3);
}

#[test]
fn test_shrink_to() {
    let mut h = H::with_capacity(INLINE_CAPACITY + 1);
    h.push("a");
    h.shrink_to(0);
    assert_eq!(h.capacity(), INLINE_CAPACITY);
    assert_eq!(h.len(), 1);

    let mut h = H::from("abc");
    h.shrink_to(4);
    assert_eq!(h.capacity(), INLINE_CAPACITY);

    let mut h = H::from_static("abc");
    assert_eq!(h.capacity(), 3);
    h.shrink_to(0);
    assert_eq!(h.capacity(), 3);
}

/// Like `OsString::push`: a surrogate pair split across the junction is
/// joined (WTF-8).
#[cfg(windows)]
#[test]
fn push_joins_split_surrogates() {
    use alloc::vec::Vec;
    use std::ffi::OsString;
    use std::os::windows::ffi::{OsStrExt, OsStringExt};

    let hi = OsString::from_wide(&[u16::from(b'a'), 0xD83D]);
    let lo = OsString::from_wide(&[0xDE00, u16::from(b'b')]);
    let mut expected = hi.clone();
    expected.push(&lo);
    for mut h in [HipOsStr::from(hi.clone()), HipOsStr::from(hi.as_os_str())] {
        h.push(&lo);
        assert_eq!(h.as_os_str(), expected.as_os_str());
        assert_eq!(h.as_encoded_bytes(), expected.as_encoded_bytes());
        assert_eq!(
            h.encode_wide().collect::<Vec<_>>(),
            [u16::from(b'a'), 0xD83D, 0xDE00, u16::from(b'b')]
        );
    }
    // lone surrogates stay as they are
    let mut h = HipOsStr::from(OsString::from_wide(&[0xD83D]));
    h.push(OsStr::new("x"));
    let mut e = OsString::from_wide(&[0xD83D]);
    e.push("x");
    assert_eq!(h.as_os_str(), e.as_os_str());
}
