//! Std trait conversions and comparisons that mirror the std types.

#![cfg(feature = "std")]

#[cfg(all(feature = "osstr", feature = "path"))]
#[test]
fn os_str_and_path_from_refs() {
    use std::ffi::OsString;
    use std::path::PathBuf;

    use hipstr::{HipOsStr, HipPath};

    let s = String::from("a/b");
    let o = OsString::from("a/b");
    let p = PathBuf::from("a/b");

    assert_eq!(HipOsStr::from(&s), s.as_str());
    assert_eq!(HipOsStr::from(p.as_path()), p.as_path());
    assert_eq!(HipOsStr::from(&p), p.as_path());
    assert_eq!(HipOsStr::from(&o), o.as_os_str());

    assert_eq!(HipPath::from(&s), p);
    assert_eq!(HipPath::from(&o), p);
    assert_eq!(HipPath::from(p.as_os_str()), p);
}

#[cfg(all(feature = "osstr", feature = "path", feature = "str"))]
#[test]
fn owned_conversions_to_path_buf() {
    use std::path::PathBuf;

    use hipstr::{HipOsStr, HipStr};

    let from_str: PathBuf = HipStr::from("a/b").into();
    assert_eq!(from_str, PathBuf::from("a/b"));
    let from_os: PathBuf = HipOsStr::from("a/b").into();
    assert_eq!(from_os, PathBuf::from("a/b"));
}

#[cfg(all(feature = "cstr", feature = "str"))]
#[test]
fn hip_cstr_try_into_string() {
    use std::ffi::CString;

    use hipstr::HipCStr;

    let c = HipCStr::try_from("abc").unwrap();
    let s = String::try_from(c).unwrap();
    assert_eq!(s, "abc");
    assert_eq!(String::try_from(CString::new("abc").unwrap()).unwrap(), s);

    let bad = HipCStr::try_from(&b"\xff"[..]).unwrap();
    let err = String::try_from(bad).unwrap_err();
    assert_eq!(err.reason().valid_up_to(), 0);
    assert_eq!(err.into_source().as_bytes(), b"\xff");
}

#[cfg(all(feature = "bytes", feature = "str"))]
#[test]
fn hip_bytes_try_into_string_preserves_source() {
    use hipstr::HipBytes;

    let bad = HipBytes::from(&b"ok\xff"[..]);
    let err = String::try_from(bad).unwrap_err();
    assert_eq!(err.reason().valid_up_to(), 2);
    assert_eq!(err.into_source().as_slice(), b"ok\xff");
}

#[cfg(all(feature = "path", feature = "str"))]
#[test]
fn path_compares_with_str_and_string() {
    use hipstr::HipPath;
    use hipstr::inline::InlinePath;

    let p = HipPath::from("a/b");
    assert_eq!(p, "a/b");
    assert_eq!("a/b", p);
    assert_eq!(p, String::from("a/b"));
    assert_eq!(String::from("a/b"), p);
    assert!(HipPath::from("a") < "b");
    assert!("a" < HipPath::from("b"));

    let inline = InlinePath::<8>::try_from_inner(std::path::Path::new("a/b")).unwrap();
    assert_eq!(inline, "a/b");
    assert_eq!("a/b", inline);
    assert_eq!(inline, String::from("a/b"));
}

#[cfg(feature = "bytes")]
#[test]
fn bytes_compare_with_mut_slice() {
    use hipstr::HipBytes;

    let mut buf = *b"ab";
    let h = HipBytes::from(&buf[..]);
    assert!(h == &mut buf[..]);
    assert!(&mut buf[..] == h);
}
