//! Differential tests for the C-string, OS-string and path families,
//! comparing random operation sequences with std's `CString`, `OsString`
//! and `PathBuf` across every size and backend.

#![cfg(all(
    not(miri),
    feature = "cstr",
    feature = "osstr",
    feature = "path",
    feature = "str",
    feature = "hip",
    feature = "small",
    feature = "tiny",
    feature = "std",
    target_has_atomic = "ptr"
))]

use std::ffi::{CStr, CString, OsStr, OsString};
use std::path::{Path, PathBuf};

use hipstr::backend::{Arc, Rc, Unique};
use hipstr::{cstr, os_string, path};
use proptest::prelude::*;

fn config() -> ProptestConfig {
    ProptestConfig {
        cases: cases(),
        failure_persistence: None,
        ..ProptestConfig::default()
    }
}

fn cases() -> u32 {
    std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(256)
}

const OPS: usize = 48;

static CSTR_POOL: &CStr = c"a C string for differential tests, long enough to be on the heap";
static OS_POOL: &str = "an OS string for differential tests, long enough to be on the heap";
static PATH_POOL: &str = "usr/local/share/hipstr/differential-test.txt";

// ---------------------------------------------------------------------------
// C strings

#[derive(Clone, Debug)]
enum CStart {
    Owned(Vec<u8>),
    Borrowed,
}

fn cstart() -> impl Strategy<Value = CStart> {
    prop_oneof![
        prop::collection::vec(1u8..=255, 0..48).prop_map(CStart::Owned),
        Just(CStart::Borrowed),
    ]
}

#[derive(Clone, Debug)]
enum COp {
    TryFrom(Vec<u8>),
    FromVecWithNul(Vec<u8>),
    Clear,
    Check,
    RoundTrip,
    TakeClone,
    DropClone,
}

fn cop() -> impl Strategy<Value = COp> {
    let raw = || prop::collection::vec(any::<u8>(), 0..32);
    let nul = || {
        prop::collection::vec(1u8..=255, 0..32).prop_map(|mut v| {
            v.push(0);
            v
        })
    };
    prop_oneof![
        raw().prop_map(COp::TryFrom),
        prop_oneof![nul(), raw()].prop_map(COp::FromVecWithNul),
        Just(COp::Clear),
        Just(COp::Check),
        Just(COp::RoundTrip),
        Just(COp::TakeClone),
        Just(COp::DropClone),
    ]
}

macro_rules! cstr_differential {
    ($name:ident, $t:ty, $borrow:ident) => {
        proptest! {
            #![proptest_config(config())]
            #[test]
            fn $name(start in cstart(), ops in prop::collection::vec(cop(), 0..OPS)) {
                type H = $t;
                let (mut h, mut v): (H, Vec<u8>) = match start {
                    CStart::Owned(d) => (
                        H::try_from(d.as_slice()).unwrap(),
                        d,
                    ),
                    CStart::Borrowed => (
                        H::$borrow(CSTR_POOL),
                        CSTR_POOL.to_bytes().to_vec(),
                    ),
                };
                let mut clones: Vec<(H, Vec<u8>)> = Vec::new();
                for op in ops {
                    match op {
                        COp::TryFrom(raw) => {
                            let got = H::try_from(raw.as_slice());
                            let want = CString::new(raw.clone());
                            prop_assert_eq!(got.is_ok(), want.is_ok());
                            if let (Ok(nh), Ok(_)) = (got, want) {
                                h = nh;
                                v = raw;
                            }
                        }
                        COp::FromVecWithNul(raw) => {
                            let got = H::from_vec_with_nul(raw.clone());
                            let want = CString::from_vec_with_nul(raw.clone());
                            prop_assert_eq!(got.is_ok(), want.is_ok());
                            if let (Ok(nh), Ok(_)) = (got, want) {
                                h = nh;
                                v = raw[..raw.len() - 1].to_vec();
                            }
                        }
                        COp::Clear => {
                            h.clear();
                            v.clear();
                        }
                        COp::Check => {
                            let want_nul = CString::new(v.clone()).unwrap().into_bytes_with_nul();
                            prop_assert_eq!(h.as_bytes(), v.as_slice());
                            prop_assert_eq!(h.as_bytes_with_nul(), want_nul.as_slice());
                            prop_assert_eq!(h.as_c_str(), CStr::from_bytes_with_nul(want_nul.as_slice()).unwrap());
                            let bytes: hipstr::Hip<hipstr::enc::Bytes, _> = h.clone().into();
                            prop_assert_eq!(bytes.as_slice(), v.as_slice());
                            let with_nul = h.clone().into_bytes_with_nul();
                            prop_assert_eq!(with_nul.as_slice(), want_nul.as_slice());
                            let as_str: Result<hipstr::Hip<hipstr::enc::Str, _>, _> =
                                h.clone().try_into();
                            prop_assert_eq!(as_str.is_ok(), std::str::from_utf8(v.as_slice()).is_ok());
                            if let Ok(s) = as_str {
                                prop_assert_eq!(s.as_str(), std::str::from_utf8(v.as_slice()).unwrap());
                            }
                        }
                        COp::RoundTrip => {
                            h = H::from(CString::from(h));
                        }
                        COp::TakeClone => clones.push((h.clone(), v.clone())),
                        COp::DropClone => { clones.pop(); }
                    }
                    prop_assert_eq!(h.as_bytes(), v.as_slice());
                    prop_assert_eq!(h.len(), v.len());
                    for (c, cv) in &clones {
                        prop_assert_eq!(c.as_bytes(), cv.as_slice(), "a clone changed");
                    }
                }
                prop_assert_eq!(CString::from(h).into_bytes(), v);
            }
        }
    };
}

cstr_differential!(cstr_wide_arc, cstr::HipCStr<'static, Arc>, borrowed);
cstr_differential!(cstr_wide_rc, cstr::HipCStr<'static, Rc>, borrowed);
cstr_differential!(cstr_wide_unique, cstr::HipCStr<'static, Unique>, borrowed);
cstr_differential!(cstr_small_arc, cstr::SmallCStr<'static, Arc>, borrowed);
cstr_differential!(cstr_small_rc, cstr::SmallCStr<'static, Rc>, borrowed);
cstr_differential!(
    cstr_small_unique,
    cstr::SmallCStr<'static, Unique>,
    borrowed
);
cstr_differential!(cstr_tiny_arc, cstr::TinyCStr<Arc>, from);
cstr_differential!(cstr_tiny_rc, cstr::TinyCStr<Rc>, from);
cstr_differential!(cstr_tiny_unique, cstr::TinyCStr<Unique>, from);

// ---------------------------------------------------------------------------
// OS strings

#[derive(Clone, Debug)]
enum OStart {
    Owned(String),
    Borrowed,
}

fn ostart() -> impl Strategy<Value = OStart> {
    prop_oneof![
        prop::collection::vec(any::<char>(), 0..32)
            .prop_map(|cs| OStart::Owned(cs.into_iter().collect())),
        Just(OStart::Borrowed),
    ]
}

#[derive(Clone, Debug)]
enum OOp {
    Push(String),
    Clear,
    MakeAsciiLowercase,
    MakeAsciiUppercase,
    Check,
    RoundTrip,
    TakeClone,
    DropClone,
}

fn oop() -> impl Strategy<Value = OOp> {
    prop_oneof![
        prop::collection::vec(any::<char>(), 0..12)
            .prop_map(|cs| OOp::Push(cs.into_iter().collect())),
        Just(OOp::Clear),
        Just(OOp::MakeAsciiLowercase),
        Just(OOp::MakeAsciiUppercase),
        Just(OOp::Check),
        Just(OOp::RoundTrip),
        Just(OOp::TakeClone),
        Just(OOp::DropClone),
    ]
}

macro_rules! os_differential {
    ($name:ident, $t:ty, $borrow:ident) => {
        proptest! {
            #![proptest_config(config())]
            #[test]
            fn $name(start in ostart(), ops in prop::collection::vec(oop(), 0..OPS)) {
                type H = $t;
                let (mut h, mut v): (H, String) = match start {
                    OStart::Owned(d) => (H::from(d.clone()), d),
                    OStart::Borrowed => (H::$borrow(OS_POOL), OS_POOL.to_string()),
                };
                let mut clones: Vec<(H, String)> = Vec::new();
                for op in ops {
                    match op {
                        OOp::Push(s) => { h.push(&s); v.push_str(&s); }
                        OOp::Clear => { h.clear(); v.clear(); }
                        OOp::MakeAsciiLowercase => {
                            h.make_ascii_lowercase();
                            v.make_ascii_lowercase();
                        }
                        OOp::MakeAsciiUppercase => {
                            h.make_ascii_uppercase();
                            v.make_ascii_uppercase();
                        }
                        OOp::Check => {
                            prop_assert_eq!(h.as_os_str(), OsStr::new(&v));
                            prop_assert_eq!(h.as_encoded_bytes(), v.as_bytes());
                            prop_assert_eq!(h.to_str(), Some(v.as_str()));
                            let lossy = h.to_string_lossy();
                            prop_assert_eq!(lossy.as_ref(), v.as_str());
                            let to_str_lossy = h.to_str_lossy();
                            prop_assert_eq!(to_str_lossy.as_str(), v.as_str());
                        }
                        OOp::RoundTrip => {
                            h = H::from(OsString::from(h));
                        }
                        OOp::TakeClone => clones.push((h.clone(), v.clone())),
                        OOp::DropClone => { clones.pop(); }
                    }
                    prop_assert_eq!(h.as_os_str(), OsStr::new(&v));
                    for (c, cv) in &clones {
                        prop_assert_eq!(c.as_os_str(), OsStr::new(cv), "a clone changed");
                    }
                }
                prop_assert_eq!(OsString::from(h), OsString::from(v));
            }
        }
    };
}

os_differential!(os_wide_arc, os_string::HipOsStr<'static, Arc>, borrowed);
os_differential!(os_wide_rc, os_string::HipOsStr<'static, Rc>, borrowed);
os_differential!(
    os_wide_unique,
    os_string::HipOsStr<'static, Unique>,
    borrowed
);
os_differential!(os_small_arc, os_string::SmallOsStr<'static, Arc>, borrowed);
os_differential!(os_small_rc, os_string::SmallOsStr<'static, Rc>, borrowed);
os_differential!(
    os_small_unique,
    os_string::SmallOsStr<'static, Unique>,
    borrowed
);
os_differential!(os_tiny_arc, os_string::TinyOsStr<Arc>, from);
os_differential!(os_tiny_rc, os_string::TinyOsStr<Rc>, from);
os_differential!(os_tiny_unique, os_string::TinyOsStr<Unique>, from);

// ---------------------------------------------------------------------------
// Paths

#[derive(Clone, Debug)]
enum PStart {
    Owned(String),
    Borrowed,
}

fn pstart() -> impl Strategy<Value = PStart> {
    prop_oneof![
        path_component().prop_map(PStart::Owned),
        Just(PStart::Borrowed),
    ]
}

fn path_component() -> impl Strategy<Value = String> {
    prop::collection::vec(
        prop_oneof![
            Just("/"),
            Just("a"),
            Just("b"),
            Just("."),
            Just(".."),
            Just("file"),
            Just("x.rs"),
            Just("dir/"),
        ],
        0..8,
    )
    .prop_map(|parts| parts.concat())
}

#[derive(Clone, Debug)]
enum POp {
    Push(String),
    Pop,
    SetFileName(String),
    SetExtension(String),
    AddExtension(String),
    Clear,
    Check,
    RoundTrip,
    TakeClone,
    DropClone,
}

fn pop() -> impl Strategy<Value = POp> {
    prop_oneof![
        prop_oneof![
            Just("x".to_string()),
            Just("dir".to_string()),
            Just("/abs".to_string()),
            Just("a/b".to_string()),
            Just("..".to_string()),
            Just(".".to_string()),
            Just("file.rs".to_string()),
        ]
        .prop_map(POp::Push),
        Just(POp::Pop),
        prop_oneof![Just("x"), Just("y.txt"), Just("file"), Just(".hidden")]
            .prop_map(|s| POp::SetFileName(s.to_string())),
        prop_oneof![Just("rs"), Just("txt"), Just("tar.gz"), Just("")]
            .prop_map(|s| POp::SetExtension(s.to_string())),
        prop_oneof![Just("rs"), Just("txt"), Just("tar.gz"), Just("")]
            .prop_map(|s| POp::AddExtension(s.to_string())),
        Just(POp::Clear),
        Just(POp::Check),
        Just(POp::RoundTrip),
        Just(POp::TakeClone),
        Just(POp::DropClone),
    ]
}

macro_rules! path_differential {
    ($name:ident, $t:ty, $borrow:ident) => {
        proptest! {
            #![proptest_config(config())]
            #[test]
            fn $name(start in pstart(), ops in prop::collection::vec(pop(), 0..OPS)) {
                type H = $t;
                let (mut h, mut v): (H, PathBuf) = match start {
                    PStart::Owned(d) => (H::from(d.as_str()), PathBuf::from(d)),
                    PStart::Borrowed => (H::$borrow(Path::new(PATH_POOL)), PathBuf::from(PATH_POOL)),
                };
                let mut clones: Vec<(H, PathBuf)> = Vec::new();
                for op in ops {
                    match op {
                        POp::Push(s) => { h.push(&s); v.push(&s); }
                        POp::Pop => prop_assert_eq!(h.pop(), v.pop()),
                        POp::SetFileName(s) => {
                            h.set_file_name(&s);
                            v.set_file_name(&s);
                        }
                        POp::SetExtension(s) => {
                            prop_assert_eq!(h.set_extension(&s), v.set_extension(&s));
                        }
                        POp::AddExtension(s) => {
                            prop_assert_eq!(h.add_extension(&s), v.add_extension(&s));
                        }
                        POp::Clear => { h.clear(); v.clear(); }
                        POp::Check => {
                            prop_assert_eq!(h.as_path(), v.as_path());
                            prop_assert_eq!(h.as_os_str(), v.as_os_str());
                            prop_assert_eq!(h.to_str(), v.to_str());
                            let h_lossy = h.to_string_lossy();
                            let v_lossy = v.to_string_lossy();
                            prop_assert_eq!(h_lossy.as_ref(), v_lossy.as_ref());
                        }
                        POp::RoundTrip => {
                            h = H::from(PathBuf::from(h));
                        }
                        POp::TakeClone => clones.push((h.clone(), v.clone())),
                        POp::DropClone => { clones.pop(); }
                    }
                    prop_assert_eq!(h.as_path(), v.as_path());
                    for (c, cv) in &clones {
                        prop_assert_eq!(c.as_path(), cv.as_path(), "a clone changed");
                    }
                }
                prop_assert_eq!(PathBuf::from(h), v);
            }
        }
    };
}

path_differential!(path_wide_arc, path::HipPath<'static, Arc>, borrowed);
path_differential!(path_wide_rc, path::HipPath<'static, Rc>, borrowed);
path_differential!(path_wide_unique, path::HipPath<'static, Unique>, borrowed);
path_differential!(path_small_arc, path::SmallPath<'static, Arc>, borrowed);
path_differential!(path_small_rc, path::SmallPath<'static, Rc>, borrowed);
path_differential!(
    path_small_unique,
    path::SmallPath<'static, Unique>,
    borrowed
);
path_differential!(path_tiny_arc, path::TinyPath<Arc>, from);
path_differential!(path_tiny_rc, path::TinyPath<Rc>, from);
path_differential!(path_tiny_unique, path::TinyPath<Unique>, from);
