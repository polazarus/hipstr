//! Tests of the public layer, through the aliases.

#![allow(
    clippy::many_single_char_names,
    clippy::nonminimal_bool,
    clippy::cmp_owned,
    clippy::items_after_statements,
    reason = "test idioms: one letter per value under test; comparison operators are tested in both directions; comparisons with owned std types are tested; helper types next to the case that uses them"
)]

use alloc::borrow::Cow;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt::Write;

use super::*;

// not under Miri on Windows: a global allocator makes Miri run std's
// Windows `System` allocator, whose header read breaks Stacked Borrows
mod cmp;
mod convert;
#[cfg(not(all(miri, windows)))]
pub mod failing_alloc;

const LONG: &str = "a string that is definitely longer than any inline capacity";

/// Tests shared by every size of a string family.
macro_rules! string_suite {
    ($name:ident, $t:ty, borrows = $borrows:expr, adopts = $adopts:expr) => {
        mod $name {
            use super::*;

            type S = $t;

            #[test]
            fn construct_and_read() {
                for text in ["", "abc", LONG] {
                    let s = S::from(text);
                    assert_eq!(s.as_str(), text);
                    assert_eq!(s.len(), text.len());
                    assert_eq!(s.is_empty(), text.is_empty());
                    assert_eq!(s, text);
                    assert_eq!(text, s);
                    assert_eq!(s, String::from(text));
                    assert_eq!(s.to_string(), text);
                    assert_eq!(&*s, text);
                }
                assert!(S::from("abc").is_inline());
                assert!(S::from(LONG).is_allocated());
                assert_eq!(S::default(), "");
            }

            #[test]
            fn string_round_trip_is_zero_copy() {
                // zero-copy where the representation adopts vectors (3
                // words), a copy into a thin buffer otherwise
                let string = String::from(LONG);
                let ptr = string.as_ptr();
                let s = S::from(string);
                assert_eq!(s.as_str().as_ptr() == ptr, $adopts);
                let back: String = s.into();
                // (a copy may land at the freed address)
                if $adopts {
                    assert_eq!(back.as_ptr(), ptr);
                }
                assert_eq!(back, LONG);
            }

            #[test]
            fn borrowing() {
                let cow = Cow::Borrowed(LONG);
                let s = S::from(cow);
                assert_eq!(s.is_borrowed(), $borrows);
                assert_eq!(s.as_borrowed().is_some(), $borrows);
                let cow: Cow<'_, str> = s.clone().into();
                assert_eq!(matches!(cow, Cow::Borrowed(_)), $borrows);
                let owned = s.into_owned();
                assert!(!owned.is_borrowed());
                assert_eq!(owned, LONG);
            }

            #[test]
            fn mutation_and_cow() {
                let a = S::from(LONG);
                let mut b = a.clone();
                b.push_str("!!");
                b.push('é');
                assert_eq!(a, LONG);
                assert_eq!(b.as_str(), alloc::format!("{LONG}!!é"));
                assert_eq!(b.pop(), Some('é'));
                b.truncate(3);
                assert_eq!(b, "a s");
                b.make_ascii_uppercase();
                assert_eq!(b, "A S");
                assert_eq!(b.as_mut_str().map(|s| s.len()), Some(3));
                write!(b, "-{}", 42).unwrap();
                assert_eq!(b, "A S-42");
                b.clear();
                assert!(b.is_empty() && b.is_inline());
            }

            #[test]
            #[should_panic(expected = "char boundary")]
            fn truncate_inside_char() {
                S::from("é").truncate(1);
            }

            #[test]
            fn guard() {
                let mut s = S::from("abc");
                s.mutate().push_str(LONG);
                assert_eq!(s.as_str(), alloc::format!("abc{LONG}"));
                assert!(s.is_allocated());
            }

            #[test]
            fn shrink() {
                let mut s = S::with_capacity(500);
                s.push_str("abc");
                assert!(s.capacity() >= 500);
                s.shrink_to_fit();
                assert!(s.is_inline());
                assert_eq!(s, "abc");
            }

            #[test]
            fn utf8() {
                let bytes: Hip<crate::enc::Bytes, _> = Hip::from(<S as Default>::default());
                assert!(S::from_utf8(bytes).unwrap().is_empty());
                let err = S::try_from(alloc::vec![0xff, 0xfe]).unwrap_err();
                assert_eq!(err.utf8_error().valid_up_to(), 0);
                let lossy = S::from_utf16_lossy(&[0x61, 0xD800]);
                assert_eq!(lossy, "a\u{FFFD}");
            }

            /// `replace`/`replacen` must agree with `str`'s for every pattern
            /// kind, including the degenerate ones.
            #[test]
            fn replacing_matches_str() {
                let samples = ["", "abc", "a-b-c", "--", "héllo", "aabbaabb", LONG];
                for haystack in samples {
                    for to in ["", "x", "yy", "é"] {
                        // a `&str` pattern, the general case
                        for from in ["", "a", "ab", "b", "-"] {
                            assert_eq!(
                                S::from(haystack).replace(from, to),
                                haystack.replace(from, to),
                                "{haystack:?}.replace({from:?}, {to:?})"
                            );
                            for count in [0, 1, 2, usize::MAX] {
                                assert_eq!(
                                    S::from(haystack).replacen(from, to, count),
                                    haystack.replacen(from, to, count),
                                    "{haystack:?}.replacen({from:?}, {to:?}, {count})"
                                );
                            }
                        }
                        // a `char` pattern, a `&[char]` pattern and a closure
                        for from in ['a', '-', 'é'] {
                            assert_eq!(
                                S::from(haystack).replace(from, to),
                                haystack.replace(from, to),
                                "{haystack:?}.replace({from:?}, {to:?})"
                            );
                        }
                        let set = ['a', 'b'];
                        assert_eq!(
                            S::from(haystack).replace(&set[..], to),
                            haystack.replace(&set[..], to)
                        );
                        assert_eq!(
                            S::from(haystack).replace(|c: char| c.is_ascii_punctuation(), to),
                            haystack.replace(|c: char| c.is_ascii_punctuation(), to)
                        );
                    }
                }

                // `to` may contain the pattern: no re-scanning happens
                for (src, from, to) in [("aaa", "a", "aa"), ("abab", "ab", "bab"), ("", "a", "aa")]
                {
                    assert_eq!(S::from(src).replace(from, to), src.replace(from, to));
                }

                // small counts with the other pattern kinds, where the
                // differential only sees `char` patterns
                let set = ['a', 'b'];
                for count in 0..=3 {
                    assert_eq!(
                        S::from("aabbaa").replacen('a', "X", count),
                        "aabbaa".replacen('a', "X", count)
                    );
                    assert_eq!(
                        S::from("aabbaa").replacen(&set[..], "X", count),
                        "aabbaa".replacen(&set[..], "X", count)
                    );
                    assert_eq!(
                        S::from("aabbaa").replacen(|c: char| c == 'b', "X", count),
                        "aabbaa".replacen(|c: char| c == 'b', "X", count)
                    );
                }

                // the remaining pattern kinds
                let owned = alloc::string::String::from("ab");
                let by_ref: &&str = &"ab";
                assert_eq!(
                    S::from("ab_ab").replace(by_ref, "-"),
                    "ab_ab".replace(by_ref, "-")
                );
                assert_eq!(
                    S::from("ab_ab").replace(&owned, "-"),
                    "ab_ab".replace(&owned, "-")
                );
                let array = ['a', 'b'];
                assert_eq!(
                    S::from("xaybz").replace(&array, "-"),
                    "xaybz".replace(&array, "-")
                );

                // the predicate is called exactly as often as `str` calls it
                let calls = core::cell::Cell::new(0usize);
                let count = |c: char| {
                    calls.set(calls.get() + 1);
                    c == 'a'
                };
                let hip: S = S::from("banana").replace(count, "-");
                let seen = calls.get();
                calls.set(0);
                let want = "banana".replace(count, "-");
                assert_eq!(hip, want);
                assert_eq!(seen, calls.get(), "same number of predicate calls");

                // the result is a value of this type, not a `String`: a short
                // result normalizes inline, as every other constructor does
                let short = S::from(LONG).replace(LONG, "x");
                assert_eq!(short, "x");
                assert!(short.is_inline());
            }

            #[test]
            fn builders() {
                assert_eq!(S::from("ab").repeat(3), "ababab");
                assert_eq!(S::concat(["a", "b", "c"]), "abc");
                assert_eq!(S::join(["a", "b", "c"], ", "), "a, b, c");
                let collected: S = "héllo".chars().collect();
                assert_eq!(collected, "héllo");
                assert_eq!(S::from("ABC").to_lowercase(), "abc");
            }

            #[test]
            #[cfg(feature = "std")]
            fn ordering_and_hash() {
                use core::hash::BuildHasher;
                let a = S::from("a");
                let b = S::from(LONG);
                assert!(a < b);
                assert!(a < *"b");
                let h = std::hash::RandomState::new();
                assert_eq!(h.hash_one(&a), h.hash_one("a"));
                let mut set = std::collections::HashSet::new();
                set.insert(b.clone());
                assert!(set.contains(LONG));
            }
        }
    };
}

string_suite!(hip_str, HipStr<'static>, borrows = true, adopts = true);
string_suite!(small_str, SmallStr<'static>, borrows = true, adopts = false);
string_suite!(tiny_str, TinyStr, borrows = false, adopts = false);
string_suite!(
    local_hip_str,
    LocalHipStr<'static>,
    borrows = true,
    adopts = true
);
string_suite!(
    local_tiny_str,
    LocalTinyStr,
    borrows = false,
    adopts = false
);

#[test]
fn sizes() {
    let w = size_of::<usize>();
    assert_eq!(size_of::<HipStr<'_>>(), 3 * w);
    assert_eq!(size_of::<SmallStr<'_>>(), 2 * w);
    assert_eq!(size_of::<TinyStr>(), w);
    assert_eq!(size_of::<Option<TinyBytes>>(), w);
    assert_eq!(HipStr::inline_capacity(), 3 * w - 1);
    assert_eq!(SmallStr::inline_capacity(), 2 * w - 1);
    assert_eq!(TinyStr::inline_capacity(), w - 1);
}

#[test]
fn covariance() {
    fn shorten<'a>(s: HipStr<'static>) -> HipStr<'a> {
        s
    }
    fn shorten_small<'a>(s: SmallStr<'static>) -> SmallStr<'a> {
        s
    }
    assert_eq!(shorten(HipStr::from_static(LONG)), LONG);
    assert_eq!(shorten_small(SmallStr::from_static(LONG)), LONG);
}

#[test]
fn const_ctors() {
    const A: HipStr<'static> = HipStr::borrowed("const");
    const B: SmallBytes<'static> = SmallBytes::borrowed(b"bytes");
    const C: TinyStr = TinyStr::new();
    assert_eq!(A, "const");
    assert_eq!(B, b"bytes".as_slice());
    assert!(C.is_empty());
}

#[test]
fn bytes() {
    let mut b = TinyBytes::from(b"abc");
    b.push(b'd');
    b.push_slice(LONG.as_bytes());
    assert_eq!(b.len(), 4 + LONG.len());
    assert_eq!(b.pop(), Some(b'y'));
    let v: Vec<u8> = Vec::from(b.clone());
    assert_eq!(v, b.as_slice());
    let mut s = HipBytes::new();
    let spare = s.spare_capacity_mut();
    spare[0].write(7);
    // SAFETY: one byte initialized, unique after `spare_capacity_mut`
    unsafe { s.set_len(1) };
    assert_eq!(s, [7].as_slice());
    let collected: SmallBytes<'_> = (0..40u8).collect();
    assert_eq!(collected.len(), 40);
}

#[test]
#[cfg(feature = "std")]
fn conversions_keep_storage() {
    let s = HipStr::from(LONG);
    let ptr = s.as_ptr();
    let b = HipBytes::from(s);
    assert_eq!(b.as_ptr(), ptr);
    let s = HipStr::from_utf8(b).unwrap();
    assert_eq!(s.as_ptr(), ptr);
    let os = HipOsStr::from(s);
    assert_eq!(os.as_encoded_bytes().as_ptr(), ptr);
    let p = HipPath::from(os);
    assert_eq!(p.as_os_str().as_encoded_bytes().as_ptr(), ptr);
    let s = HipStr::try_from(p).unwrap();
    assert_eq!(s.as_ptr(), ptr);
}

#[test]
#[cfg(feature = "std")]
fn os_and_path() {
    let mut os = SmallOsStr::from("dir");
    os.push("/file");
    assert_eq!(os, std::ffi::OsStr::new("dir/file"));
    assert_eq!(os.to_str(), Some("dir/file"));
    let p = TinyPath::from(std::path::PathBuf::from("a/b"));
    assert_eq!(p.as_path().file_name(), Some(std::ffi::OsStr::new("b")));
    let borrowed = HipPath::borrowed(std::path::Path::new(LONG));
    assert!(borrowed.is_borrowed());
}

#[test]
#[allow(clippy::reversed_empty_ranges, reason = "tests the error")]
fn slicing() {
    let s = HipStr::from(LONG);
    let sub = s.slice(2..40);
    assert_eq!(sub, &LONG[2..40]);
    assert_eq!(sub.as_ptr(), s[2..].as_ptr(), "shares storage");
    let short = 2..2 + HipStr::inline_capacity();
    assert!(s.slice(short).is_inline(), "small slices are copied inline");
    assert_eq!(
        s.try_slice(5..1).unwrap_err().kind(),
        slice::SliceErrorKind::StartGreaterThanEnd
    );
    let accent = HipStr::from("é");
    let e = accent.try_slice(1..).unwrap_err();
    assert_eq!(e.kind(), slice::SliceErrorKind::StartNotACharBoundary);
    let word = &s[2..8];
    assert_eq!(s.slice_ref(word), "string");
    assert!(s.try_slice_ref("elsewhere").is_none());
    // containment is by address, which is what `subslice_range` reports: a
    // piece of the same allocation outside the slice is not inside, neither
    // is something that encloses it, while an empty one at its end is
    let inner = s.slice(2..8);
    assert!(
        inner.try_slice_ref(&s[0..4]).is_none(),
        "same buffer, outside the slice"
    );
    assert!(
        inner.try_slice_ref(&s[..]).is_none(),
        "the slice is not inside something that encloses it"
    );
    assert_eq!(
        inner.try_slice_ref(&inner[inner.len()..]),
        Some(HipStr::default()),
        "empty at the end"
    );
    let b = HipBytes::from(LONG.as_bytes());
    assert_eq!(b.slice(..=1), b"a ".as_slice());
}

/// Every `const` accessor, evaluated at compile time for every alias: if one
/// stops being `const`, this fails to build.
///
/// Values with drop glue cannot be dropped in a const context, hence the
/// `forget` calls.
mod const_accessors {
    use core::mem::forget;

    use super::*;

    /// Encoding-agnostic accessors, available for every family.
    macro_rules! agnostic {
        ($($t:ty),* $(,)?) => {$(
            const _: () = {
                let h = <$t>::new();
                assert!(h.len() == 0);
                assert!(h.is_empty());
                assert!(!h.as_ptr().is_null());
                assert!(h.is_inline());
                assert!(!h.is_borrowed());
                assert!(!h.is_allocated());
                assert!(<$t>::inline_capacity() > 0);
                forget(h);
            };
        )*};
    }

    agnostic!(HipStr<'static>, SmallStr<'static>, TinyStr, LocalTinyStr);
    agnostic!(HipBytes<'static>, SmallBytes<'static>, TinyBytes);
    agnostic!(HipCStr<'static>, SmallCStr<'static>, TinyCStr);
    #[cfg(feature = "bstr")]
    agnostic!(HipBStr<'static>, SmallBStr<'static>, TinyBStr);

    #[cfg(feature = "bstr")]
    const _: () = {
        let b = SmallBStr::borrowed_bytes(b"bytes, longer than any inline capacity!");
        assert!(b.is_borrowed() && b.as_bytes().len() == 39);
        assert!(b.as_borrowed().is_some() && !b.as_ptr().is_null());
        let _: &::bstr::BStr = b.as_bstr();
        forget(b);
        let empty = TinyBStr::new();
        let i = TinyBStr::try_inline(empty.as_bstr());
        assert!(i.is_some());
        forget(i);
        forget(empty);
        let x = HipBStr::borrowed_bytes(b"x");
        forget(HipBStr::inline(x.as_bstr()));
        forget(x);
    };

    /// C string accessors, every size.
    macro_rules! cstr_accessors {
        ($($t:ty),* $(,)?) => {$(
            const _: () = {
                // 2 characters + NUL: fits the 1-word inline buffer on 32-bit too
                let c = <$t>::inline(c"ab");
                assert!(c.len() == 2 && !c.is_empty() && c.is_inline());
                assert!(c.as_c_str().count_bytes() == 2);
                assert!(c.as_bytes().len() == 2);
                assert!(c.as_bytes_with_nul().len() == 3);
                assert!(!c.as_ptr().is_null());
                let b = c.into_bytes_with_nul();
                assert!(b.as_slice().len() == 3);
                forget(b);
                let e = <$t>::new();
                assert!(e.is_empty() && e.as_bytes_with_nul().len() == 1);
                forget(e);
                let r = <$t>::try_inline(c"definitely longer than any inline capacity");
                assert!(r.is_none());
                forget(r);
            };
        )*};
    }

    cstr_accessors!(HipCStr<'static>, SmallCStr<'static>, TinyCStr);

    const _: () = {
        let c = HipCStr::borrowed(c"borrowed C string, longer than inline");
        assert!(c.is_borrowed() && c.as_borrowed().is_some());
        let r = c.into_borrowed();
        assert!(r.is_ok());
        forget(r);
        forget(SmallCStr::from_static(c"static"));
    };
    #[cfg(feature = "std")]
    agnostic!(HipOsStr<'static>, SmallOsStr<'static>, TinyOsStr);
    #[cfg(feature = "std")]
    agnostic!(HipPath<'static>, SmallPath<'static>, TinyPath);

    /// OS string accessors, every size (`as_os_str` itself cannot be `const`).
    #[cfg(feature = "std")]
    macro_rules! os_accessors {
        ($($t:ty),* $(,)?) => {$(
            const _: () = {
                let o = <$t>::from_static("os string, longer than any inline capacity");
                assert!(o.as_encoded_bytes().len() == 42 && o.len() == 42);
                assert!(!o.as_ptr().is_null());
                forget(o);
            };
        )*};
    }

    #[cfg(feature = "std")]
    os_accessors!(HipOsStr<'static>, SmallOsStr<'static>);

    /// String accessors on a borrowed value.
    macro_rules! borrowed_str {
        ($str:ty, $byt:ty) => {
            const _: () = {
                let s = <$str>::borrowed("hello, this is longer than any inline buffer");
                assert!(s.is_borrowed());
                assert!(s.as_str().len() == 44);
                assert!(s.as_bytes().len() == 44);
                assert!(!s.as_ptr().is_null());
                assert!(s.as_borrowed().is_some());
                let r = s.into_borrowed();
                match r.as_ref() {
                    Ok(b) => assert!(b.len() == 44),
                    Err(_) => panic!("not borrowed"),
                }
                forget(r);

                let s = <$str>::from_static("static");
                assert!(s.as_str().len() == 6);
                forget(s);

                let b = <$byt>::borrowed(b"bytes");
                assert!(b.as_slice().len() == 5);
                assert!(!b.as_ptr().is_null());
                assert!(b.as_borrowed().is_some());
                // SAFETY: ASCII
                let s = unsafe { <$str>::from_utf8_unchecked(b) };
                assert!(s.as_str().len() == 5);
                forget(s);
            };
        };
    }

    borrowed_str!(HipStr<'static>, HipBytes<'static>);
    borrowed_str!(SmallStr<'static>, SmallBytes<'static>);

    /// `inline` / `try_inline` for every string and byte alias.
    macro_rules! inline_ctors {
        ($($str:ty, $byt:ty);* $(;)?) => {$(
            const _: () = {
                let s = <$str>::inline("abc");
                assert!(s.is_inline() && s.as_str().len() == 3);
                forget(s);
                let b = <$byt>::inline(b"abc");
                assert!(b.is_inline() && b.as_slice().len() == 3);
                forget(b);
                let r = <$str>::try_inline("longer than any inline capacity, really");
                assert!(r.is_none());
                forget(r);
            };
        )*};
    }

    inline_ctors!(HipStr<'static>, HipBytes<'static>; SmallStr<'static>, SmallBytes<'static>; TinyStr, TinyBytes);

    // `Tiny*` types cannot borrow: check the typed accessors on empty values.
    #[allow(
        clippy::assert_is_empty,
        reason = "a const context: `assert_eq!` is not const"
    )]
    const _: () = {
        let s = TinyStr::new();
        assert!(s.as_str().is_empty());
        assert!(s.as_bytes().is_empty());
        assert!(s.as_borrowed().is_none());
        let r = s.into_borrowed();
        assert!(r.is_err());
        forget(r);
        let b = TinyBytes::new();
        assert!(b.as_slice().is_empty());
        assert!(!b.as_ptr().is_null());
        let r = TinyStr::from_utf8(b);
        assert!(r.is_ok());
        forget(r);
    };
}

#[test]
fn str_patterns_share_storage() {
    let text = "  first line, with words\nsecond line: more words here  ";
    let s = HipStr::from(text);
    let inside = |h: &HipStr<'_>| {
        let range = s.as_bytes().as_ptr_range();
        range.contains(&h.as_ptr()) || h.is_inline()
    };

    let trimmed = s.trim();
    assert_eq!(trimmed, text.trim());
    assert!(inside(&trimmed) && !trimmed.is_inline());

    let lines: Vec<_> = s.lines().collect();
    assert_eq!(lines, text.lines().collect::<Vec<_>>());
    assert!(lines.iter().all(inside));

    let words: Vec<_> = s.split_whitespace().collect();
    assert_eq!(words, text.split_whitespace().collect::<Vec<_>>());
    let rev: Vec<_> = s.rsplit(' ').collect();
    assert_eq!(rev, text.rsplit(' ').collect::<Vec<_>>());
    let n: Vec<_> = s.splitn(2, ',').collect();
    assert_eq!(n, text.splitn(2, ',').collect::<Vec<_>>());

    let (a, b) = s.split_once('\n').unwrap();
    assert_eq!((a.as_str(), b.as_str()), text.split_once('\n').unwrap());
    assert!(inside(&b) && !b.is_inline());

    let idx: Vec<_> = s
        .match_indices("words")
        .map(|(i, m)| (i, m.len()))
        .collect();
    assert_eq!(idx, alloc::vec![(19, 5), (43, 5)]);
    assert_eq!(
        s.trim_matches(' ').strip_prefix("first").unwrap().len(),
        text.trim().len() - 5
    );
    assert_eq!(s.trim_end_matches(char::is_whitespace), text.trim_end());
    assert!(s.strip_suffix("nope").is_none());

    // borrowed input: results stay borrowed, with the original lifetime
    let borrowed = HipStr::borrowed(text);
    let last = borrowed.split('\n').next_back().unwrap();
    assert!(last.is_borrowed());
    assert_eq!(last.into_borrowed().unwrap().as_ptr(), text[25..].as_ptr());
}

/// Reference counting across threads, for every size. Run under loom with
/// `RUSTFLAGS="--cfg loom" cargo test --release --all-features --features loom loom`.
#[cfg(any(all(loom, feature = "loom"), feature = "std"))]
mod loom_threads {
    #[cfg(not(all(loom, feature = "loom")))]
    use std::{sync, thread};

    #[cfg(all(loom, feature = "loom"))]
    use loom::{sync, thread};

    use super::*;

    fn model(f: impl Fn() + Send + Sync + 'static) {
        #[cfg(all(loom, feature = "loom"))]
        loom::model(f);
        #[cfg(not(all(loom, feature = "loom")))]
        f();
    }

    macro_rules! threads_suite {
        ($name:ident, $t:ty, $get_mut:ident) => {
            mod $name {
                use super::*;

                #[test]
                fn loom_clone_move_and_drop() {
                    model(|| {
                        for mut s in [<$t>::from(LONG), <$t>::from(String::from(LONG))] {
                            let threads = [(); 2].map(|_| {
                                let s = s.clone();
                                thread::spawn(move || {
                                    assert_eq!(s, LONG);
                                    drop(s);
                                })
                            });
                            for t in threads {
                                t.join().unwrap();
                            }
                            // every clone is gone: unique again, writable in place
                            assert!(s.$get_mut().is_some());
                        }
                    });
                }

                #[test]
                fn loom_orderly_drop() {
                    model(|| {
                        let (tx, rx) = sync::mpsc::channel::<$t>();
                        let s = <$t>::from(LONG);
                        let t1 = thread::spawn(move || {
                            let s = rx.recv().unwrap();
                            assert_eq!(s, LONG);
                        });
                        let t2 = thread::spawn(move || {
                            tx.send(s.clone()).unwrap();
                            drop(s);
                        });
                        t1.join().unwrap();
                        t2.join().unwrap();
                    });
                }
            }
        };
    }

    threads_suite!(hip_str, HipStr<'static>, as_mut_str);
    threads_suite!(small_str, SmallStr<'static>, as_mut_str);
    threads_suite!(tiny_str, TinyStr, as_mut_str);

    #[test]
    fn loom_shared_to_tiny_conversion() {
        model(|| {
            let s: HipStr<'static> = HipStr::from(LONG);
            let reader = s.clone();
            let t = thread::spawn(move || {
                assert_eq!(reader, LONG);
                drop(reader);
            });
            let tiny: TinyStr = s.to_converted();
            assert_eq!(tiny, LONG);
            drop(s);
            t.join().unwrap();
            assert_eq!(tiny, LONG);
        });
    }

    #[test]
    fn loom_cow_unshare_vs_clone_drop() {
        model(|| {
            let s: HipStr<'static> = HipStr::from(LONG);
            let keep = s.clone();
            let t = thread::spawn(move || drop(keep));
            let mut s = s;
            s.push('!');
            assert_eq!(s, alloc::format!("{LONG}!"));
            t.join().unwrap();
        });
    }

    #[test]
    fn loom_wide_slice_split_vs_drop() {
        model(|| {
            let s: HipStr<'static> = HipStr::from(LONG);
            let tail = s.slice(7..40);
            let t = thread::spawn(move || drop(s));
            t.join().unwrap();
            assert_eq!(tail, &LONG[7..40]);

            let mut s: HipStr<'static> = HipStr::from(LONG);
            let tail = s.split_off(30);
            let t = thread::spawn(move || drop(s));
            t.join().unwrap();
            assert_eq!(tail, &LONG[30..]);
        });
    }

    #[test]
    fn loom_shared_append_to_empty_tiny() {
        model(|| {
            let mut source: HipBytes<'static> = HipBytes::from(LONG.as_bytes());
            let reader = source.clone();
            let t = thread::spawn(move || {
                assert_eq!(Vec::from(reader), LONG.as_bytes());
            });
            let mut target: TinyBytes = TinyBytes::default();
            target.append(&mut source);
            assert_eq!(target, LONG.as_bytes());
            assert!(source.is_empty());
            t.join().unwrap();
            assert_eq!(target, LONG.as_bytes());
        });
    }
}

/// Conversion and comparison glue, family by family (one call per impl).
mod glue {
    use alloc::boxed::Box;

    use super::*;

    #[test]
    fn str_glue() {
        let s: SmallStr = SmallStr::from('é');
        assert_eq!(s, "é");
        assert_eq!(<SmallStr as AsRef<[u8]>>::as_ref(&s), "é".as_bytes());
        let parsed: TinyStr = LONG.parse().unwrap();
        assert_eq!(parsed, LONG);

        let mut e = HipStr::new();
        e.extend(["ab", "cd"]);
        assert_eq!(e, "abcd");
        let c: SmallStr = ["x", "y", LONG].into_iter().collect();
        assert_eq!(c.len(), LONG.len() + 2);

        assert_eq!(HipStr::try_from(b"ok".as_slice()).unwrap(), "ok");
        assert!(HipStr::try_from(b"\xff".as_slice()).is_err());
        let bytes = HipBytes::from(LONG.as_bytes());
        assert_eq!(HipStr::try_from(&bytes).unwrap(), LONG);
        let ptr = bytes.as_ptr();
        let s = HipStr::try_from(bytes).unwrap();
        assert_eq!(s.as_ptr(), ptr, "no copy");
        let bad = HipStr::try_from(HipBytes::from(b"\xffbad")).unwrap_err();
        assert_eq!(bad.as_source().as_slice(), b"\xffbad");
        assert_eq!(bad.reason().valid_up_to(), 0);

        let b: HipBytes = s.clone().into();
        assert_eq!(b.as_ptr(), ptr);
        let v: Vec<u8> = s.clone().into();
        assert_eq!(v, LONG.as_bytes());
        assert_eq!(s.cmp(&HipStr::from("b")), "a".cmp("b"));
        assert_eq!(
            Some(core::cmp::Ordering::Less),
            s.partial_cmp(&HipStr::from("b"))
        );
        let owned: Cow<'_, str> = Cow::Owned(LONG.to_string());
        assert_eq!(HipStr::from(owned), LONG);
        let boxed: Box<str> = LONG.into();
        assert_eq!(SmallStr::from(boxed), LONG);
        assert_eq!(HipStr::new().repeat(0), "");
        assert_eq!(HipStr::from("ab").repeat(0), "");
        assert_eq!(HipStr::from("").repeat(usize::MAX), "");
    }

    #[test]
    #[cfg(feature = "std")]
    fn str_std_glue() {
        use std::net::ToSocketAddrs;

        let s = SmallStr::from("dir/file");
        let os: &std::ffi::OsStr = s.as_ref();
        let p: &std::path::Path = s.as_ref();
        assert_eq!(os, "dir/file");
        assert_eq!(p.file_name(), Some(std::ffi::OsStr::new("file")));
        assert_eq!(std::ffi::OsString::from(s), "dir/file");
        let addr = HipStr::from("127.0.0.1:80")
            .to_socket_addrs()
            .unwrap()
            .next();
        assert_eq!(addr.unwrap().port(), 80);
    }

    #[test]
    fn bytes_glue() {
        let mut b = TinyBytes::new();
        b.reserve(100);
        assert!(b.capacity() >= 100);
        b.extend_from_slice(b"abc");
        b.extend(b"def");
        assert_eq!(b, b"abcdef");
        assert_eq!(b.repeat(0), b"");
        assert_eq!(HipBytes::from(b"".as_slice()).repeat(usize::MAX), b"");
    }

    #[test]
    fn bytes_pop_if_cow_and_mutations() {
        let data = b"abc";
        let mut borrowed = HipBytes::borrowed(data);
        assert_eq!(borrowed.pop_if(|b| *b == b'c'), Some(b'c'));
        assert!(borrowed.is_borrowed());
        assert_eq!(borrowed, b"ab");

        let mut borrowed = HipBytes::borrowed(data);
        assert_eq!(borrowed.pop_if(|_| false), None);
        assert!(borrowed.is_borrowed(), "no copy when nothing changes");

        let mut borrowed = HipBytes::borrowed(data);
        let mut seen = 0u8;
        assert_eq!(
            borrowed.pop_if(|b| {
                seen = *b;
                *b = b'z';
                false
            }),
            None
        );
        assert_eq!(seen, b'c');
        assert_eq!(borrowed, b"abz");
        assert!(!borrowed.is_borrowed(), "retained mutation copied");
        assert_eq!(data, b"abc");

        // Shared heap value: rejecting unchanged leaves it shared; accepting
        // returns the (possibly mutated) byte without copying the buffer.
        let long = LONG.as_bytes();
        let mut shared = HipBytes::from(long);
        let keep = shared.clone();
        let ptr = shared.as_ptr();
        assert_eq!(
            shared.pop_if(|b| {
                *b = b'Z';
                true
            }),
            Some(b'Z')
        );
        assert_eq!(shared.as_slice(), &long[..long.len() - 1]);
        assert_eq!(shared.as_ptr(), ptr);
        assert_eq!(keep.as_slice(), long, "other handle untouched");

        let mut shared = HipBytes::from(long);
        let keep = shared.clone();
        assert_eq!(
            shared.pop_if(|b| {
                *b = b'!';
                false
            }),
            None
        );
        let mut expected = long.to_vec();
        *expected.last_mut().unwrap() = b'!';
        assert_eq!(shared.as_slice(), expected.as_slice());
        assert_ne!(shared.as_ptr(), keep.as_ptr(), "copy-on-write on mutation");
        assert_eq!(keep.as_slice(), long);
    }

    #[test]
    fn cstr_glue() {
        let c = HipCStr::try_from(String::from(LONG)).unwrap();
        assert_eq!(c.len(), LONG.len());
        let b: HipBytes = c.clone().into();
        assert_eq!(b, LONG.as_bytes());
        let v: Vec<u8> = c.into();
        assert_eq!(v, LONG.as_bytes());
        let latin1 = SmallCStr::try_from(b"caf\xe9".as_slice()).unwrap();
        let back = crate::SmallStr::try_from(latin1).unwrap_err();
        assert_eq!(back.reason().valid_up_to(), 3);
        assert_eq!(back.into_source().as_bytes(), b"caf\xe9");
    }

    #[test]
    #[cfg(feature = "std")]
    fn os_str_glue() {
        use std::ffi::{OsStr, OsString};
        use std::path::Path;

        const S: HipOsStr<'static> = HipOsStr::from_static("static");
        assert!(S.is_borrowed());
        let b = SmallOsStr::borrowed("borrowed");
        assert!(b.is_borrowed());
        assert_eq!(
            <SmallOsStr as AsRef<Path>>::as_ref(&b),
            Path::new("borrowed")
        );

        let boxed: Box<str> = LONG.into();
        assert_eq!(HipOsStr::from(boxed), OsStr::new(LONG));
        assert_eq!(HipOsStr::from(Cow::Borrowed(LONG)), OsStr::new(LONG));
        assert_eq!(HipOsStr::from(&HipStr::from(LONG)), OsStr::new(LONG));

        let os = TinyOsStr::from(LONG);
        assert_eq!(os.to_string_lossy(), LONG);
        let bytes: TinyBytes = os.clone().into();
        assert_eq!(bytes, LONG.as_bytes());
        let v: Vec<u8> = os.clone().into();
        assert_eq!(v, LONG.as_bytes());
        assert_eq!(OsString::from(os), OsString::from(LONG));
    }

    #[test]
    #[cfg(feature = "std")]
    fn path_glue() {
        use std::ffi::{OsStr, OsString};
        use std::path::Path;

        const P: HipPath<'static> = HipPath::from_static("/static");
        assert!(P.is_borrowed());
        let b = SmallPath::borrowed("borrowed");
        assert!(b.is_borrowed());
        assert_eq!(<SmallPath as AsRef<OsStr>>::as_ref(&b), "borrowed");

        let p = HipPath::from(OsString::from(LONG));
        let os = HipOsStr::from(LONG);
        assert!(p == os && os == p);
        let boxed: Box<str> = LONG.into();
        assert_eq!(HipPath::from(boxed), p);
        assert_eq!(HipPath::from(Cow::Borrowed(LONG)), p);
        assert_eq!(HipPath::from(Cow::Borrowed(OsStr::new(LONG))), p);
        assert_eq!(HipPath::from(&HipStr::from(LONG)), p);
        assert_eq!(HipPath::from(&os), p);

        assert_eq!(HipOsStr::from(&p), os);
        assert_eq!(OsString::from(p.clone()), OsString::from(LONG));
        assert_eq!(HipOsStr::from(p.clone()), os);
        assert_eq!(HipOsStr::from(p), os);
        assert_eq!(SmallPath::from(LONG).as_path(), Path::new(LONG));
    }

    #[test]
    #[cfg(feature = "bstr")]
    fn bstr_glue() {
        use ::bstr::{BStr, BString, ByteSlice};

        const B: SmallBStr<'static> = SmallBStr::borrowed_bytes(b"bytes");
        assert!(B.is_borrowed());
        let mut s = HipBStr::from(LONG);
        assert!(s.as_mut_bytes().is_some(), "unique");
        let shared = s.clone();
        let mut s2 = shared.clone();
        assert!(s2.as_mut_bytes().is_none(), "shared");
        s2.to_mut_bytes()[0] = b'A';
        assert_eq!(s2[0], b'A');
        assert_eq!(s.pop(), Some(b'y'));
        s.truncate(3);
        assert_eq!(s, b"a s".as_bstr());

        let b: HipBytes = shared.clone().into();
        assert_eq!(b, LONG.as_bytes());
        let v: Vec<u8> = shared.clone().into();
        assert_eq!(v, LONG.as_bytes());
        assert_eq!(HipStr::try_from(shared).unwrap(), LONG);
        assert!(HipStr::try_from(HipBStr::from(b"\xff")).is_err());

        // bstr glue on bytes and strings
        let bs = BString::from(LONG);
        let hb = HipBytes::from(bs.clone());
        let hs = HipStr::from(LONG);
        assert!(hb == bs && bs == hb && hs == bs && bs == hs);
        let r: &BStr = bs.as_ref();
        assert!(hb <= r && r <= hb && hs >= bs && bs >= hs);
        assert_eq!(<HipStr as AsRef<BStr>>::as_ref(&hs), r);
        assert_eq!(HipBytes::from(Cow::Borrowed(r)), hb);
        assert_eq!(HipBytes::from(Cow::<BStr>::Owned(bs.clone())), hb);
        assert_eq!(BString::from(hb), bs);
    }

    #[test]
    fn slice_error_formats() {
        let s = HipStr::from("abc");
        let e = s.try_slice(1..10).unwrap_err();
        let dbg = alloc::format!("{e:?}");
        assert!(dbg.contains("SliceError"), "{dbg}");
        let b = HipBytes::from(b"abc");
        let e = b.try_slice(4..).unwrap_err();
        assert_ne!(alloc::format!("{e}"), "");
        assert_ne!(alloc::format!("{e:?}"), "");
        for kind in [
            slice::SliceErrorKind::StartGreaterThanEnd,
            slice::SliceErrorKind::StartOutOfBounds,
            slice::SliceErrorKind::EndOutOfBounds,
            slice::SliceErrorKind::StartNotACharBoundary,
            slice::SliceErrorKind::EndNotACharBoundary,
        ] {
            assert!(alloc::format!("{kind}").contains("index"));
        }
    }

    #[test]
    #[expect(clippy::redundant_comparisons, reason = "both directions are asserted")]
    fn into_std_owned_and_reverse_order() {
        let s = HipStr::from(LONG);
        assert!("a" < s && s > "a" && String::from("a") < s);
        assert_eq!(String::from(s.clone()), LONG);
        assert_eq!(
            Vec::<u8>::from(HipBytes::from(LONG.as_bytes())),
            LONG.as_bytes()
        );
        assert_eq!(
            alloc::ffi::CString::from(TinyCStr::from(c"c")).as_c_str(),
            c"c"
        );
    }
}

/// Std parity details the differential tests do not reach: panics, panic
/// safety, leaked iterators, trait impls.
mod parity {
    use alloc::boxed::Box;
    use alloc::rc::Rc;
    use alloc::sync::Arc;
    use alloc::vec;

    use super::*;

    #[test]
    #[should_panic(expected = "insertion index (is 4) should be <= len (is 3)")]
    fn insert_out_of_bounds() {
        HipBytes::from(b"abc").insert(4, 0);
    }

    #[test]
    #[should_panic(expected = "removal index (is 3) should be < len (is 3)")]
    fn remove_out_of_bounds() {
        SmallBytes::from(b"abc").remove(3);
    }

    #[test]
    #[should_panic(expected = "range end index 5 out of range for slice of length 3")]
    fn drain_out_of_bounds() {
        let _ = TinyBytes::from(b"abc").drain(1..5);
    }

    #[test]
    #[should_panic(expected = "slice index starts at 2 but ends at 1")]
    #[allow(clippy::reversed_empty_ranges, reason = "tests the panic")]
    fn drain_reversed() {
        let _ = HipBytes::from(b"abc").drain(2..1);
    }

    #[test]
    #[should_panic(expected = "is not a char boundary")]
    fn str_insert_not_on_boundary() {
        HipStr::from("é").insert(1, 'x');
    }

    #[test]
    #[should_panic(expected = "is not a char boundary")]
    fn str_drain_not_on_boundary() {
        let _ = SmallStr::from("é").drain(..1);
    }

    #[test]
    #[cfg(feature = "std")]
    fn retain_is_panic_safe() {
        let mut b = HipBytes::from(LONG.as_bytes());
        let mut seen = 0;
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            b.retain(|&x| {
                seen += 1;
                assert!(seen < 10, "boom");
                x != b' '
            });
        }));
        assert!(r.is_err());
        // the first 9 bytes were filtered, the rest kept as is
        let mut expected: Vec<u8> = LONG.as_bytes()[..9]
            .iter()
            .copied()
            .filter(|&x| x != b' ')
            .collect();
        expected.extend_from_slice(&LONG.as_bytes()[9..]);
        assert_eq!(b, expected.as_slice());

        let mut s = HipStr::from("é a é b é c");
        let mut n = 0;
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            s.retain(|c| {
                n += 1;
                assert!(n < 5, "boom");
                c != ' '
            });
        }));
        assert!(r.is_err());
        assert_eq!(s, "éaé b é c", "valid UTF-8, unvisited part kept");
    }

    /// `RawDrain`'s drop guard removes its range while unwinding too, for
    /// both byte and string buffers.
    #[cfg(feature = "std")]
    #[test]
    fn drain_drop_on_panic_removes_range() {
        let mut b = HipBytes::from(LONG.as_bytes());
        let expected = [&LONG.as_bytes()[..1], &LONG.as_bytes()[10..]].concat();
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let _drain = b.drain(1..10);
            panic!("unwind while draining bytes");
        }));
        assert!(r.is_err());
        assert_eq!(b.as_slice(), expected.as_slice());

        let mut s = HipStr::from(LONG);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let _drain = s.drain(..5);
            panic!("unwind while draining str");
        }));
        assert!(r.is_err());
        assert_eq!(s, &LONG[5..]);
    }

    /// `Compact`'s drop guard restores a `HipMut` buffer on a predicate panic.
    #[cfg(feature = "std")]
    #[test]
    fn hip_mut_compact_panic_keeps_rest() {
        let mut b = HipBytes::from(b"abcdef" as &[u8]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let mut m = b.mutate();
            m.retain(|&x| {
                assert!(x != b'c', "stop");
                x != b'b'
            });
        }));
        assert!(r.is_err());
        assert_eq!(b, b"acdef" as &[u8]);
    }

    /// `RawExtractIf`'s drop guard restores a direct `Hip` buffer on a filter
    /// panic.
    #[cfg(feature = "std")]
    #[test]
    fn hip_extract_if_panic_keeps_rest() {
        let mut b = HipBytes::from(b"abcdef" as &[u8]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let mut seen = 0;
            b.extract_if(.., |x| {
                seen += 1;
                assert!(seen < 4, "stop");
                *x == b'b'
            })
            .for_each(drop);
        }));
        assert!(r.is_err());
        assert_eq!(b, b"acdef" as &[u8]);
    }

    /// `RawSplice`'s drain guard removes the replaced range when the
    /// replacement iterator panics through a `HipMut` buffer.
    #[cfg(feature = "std")]
    #[test]
    fn hip_mut_splice_panic_removes_range() {
        let mut b = HipBytes::from(b"abcdef" as &[u8]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let mut m = b.mutate();
            drop(m.splice(
                1..4,
                core::iter::once(b'x').chain(core::iter::from_fn(|| -> Option<u8> {
                    panic!("replacement")
                })),
            ));
        }));
        assert!(r.is_err());
        assert_eq!(b, b"aef" as &[u8]);
    }

    #[test]
    fn leaked_iterators_leave_the_value_unchanged() {
        let mut b = HipBytes::from(LONG.as_bytes());
        core::mem::forget(b.drain(1..10));
        assert_eq!(b, LONG.as_bytes());
        let mut s = HipStr::from(LONG);
        core::mem::forget(s.drain(..5));
        assert_eq!(s, LONG);
    }

    #[test]
    fn untouched_borrowed_values_stay_borrowed() {
        let mut b = HipBytes::borrowed(LONG.as_bytes());
        b.retain(|_| true);
        b.dedup();
        drop(b.drain(3..3));
        assert!(b.is_borrowed());
        let mut s = SmallStr::borrowed(LONG);
        s.retain(|_| true);
        s.replace_range(2..2, "");
        assert!(s.is_borrowed());
    }

    #[test]
    fn drain_both_ends() {
        let mut b = HipBytes::from(b"abcdef");
        let mut d = b.drain(1..5);
        assert_eq!(d.len(), 4);
        assert_eq!((d.next(), d.next_back()), (Some(b'b'), Some(b'e')));
        assert_eq!(d.as_slice(), b"cd");
        drop(d);
        assert_eq!(b, b"af");

        let mut s = HipStr::from("αβγδ");
        let mut d = s.drain(2..6);
        assert_eq!(d.as_str(), "βγ");
        assert_eq!(d.next_back(), Some('γ'));
        drop(d);
        assert_eq!(s, "αδ");
    }

    #[test]
    fn try_reserve_errors_are_std() {
        let mut b = TinyBytes::from(b"x");
        let e: alloc::collections::TryReserveError = b.try_reserve(usize::MAX).unwrap_err();
        assert_ne!(alloc::format!("{e}"), "");
        b.try_reserve_exact(10).unwrap();
        assert!(b.capacity() >= 11);
        b.reserve_exact(100);
        assert!(b.capacity() >= 101);
    }

    #[test]
    fn mutable_access_is_copy_on_write() {
        let a = HipBytes::from(LONG.as_bytes());
        let mut b = a.clone();
        b[0] = b'A';
        assert_eq!(a[0], b'a');
        assert_eq!(b[0], b'A');
        for x in &mut b {
            *x = x.to_ascii_uppercase();
        }
        assert_eq!(a, LONG.as_bytes());
        let mut s = HipStr::from(LONG);
        let t = s.clone();
        s.make_ascii_uppercase();
        <HipStr as AsMut<str>>::as_mut(&mut s).make_ascii_lowercase();
        assert_eq!(s, t);
    }

    #[test]
    fn iterators_and_arrays() {
        let b = SmallBytes::from(b"abc");
        assert_eq!((&b).into_iter().count(), 3);
        let mut it = b.clone().into_iter();
        assert_eq!(it.next_back(), Some(b'c'));
        assert_eq!(it.as_slice(), b"ab");
        assert_eq!(it.collect::<Vec<_>>(), b"ab");
        let arr: [u8; 3] = b.clone().try_into().unwrap();
        assert_eq!(&arr, b"abc");
        assert!(<[u8; 2]>::try_from(b).is_err());
        assert_eq!(HipBytes::from([1u8, 2]), [1, 2]);
        assert_eq!(HipBytes::from("str"), b"str");
        assert_eq!(HipBytes::from(String::from(LONG)), LONG.as_bytes());
    }

    #[test]
    fn string_operators_and_collections() {
        let s = HipStr::from("a") + "b";
        let mut s = s;
        s += "c";
        assert_eq!(s, "abc");
        let parts = vec![String::from("x"), String::from("y")];
        assert_eq!(parts.into_iter().collect::<TinyStr>(), "xy");
        let mut e = SmallStr::new();
        e.extend([Cow::Borrowed("1"), Cow::Owned(String::from("2"))]);
        e.extend([HipStr::from("3")]);
        e.extend(['4', '5'].iter());
        assert_eq!(e, "12345");
        let boxed: Box<str> = e.clone().into();
        let rc: Rc<str> = e.clone().into();
        let arc: Arc<str> = e.into();
        assert!(&*boxed == "12345" && &*rc == "12345" && &*arc == "12345");
        let c = HipStr::try_from(alloc::ffi::CString::new("c").unwrap()).unwrap();
        assert_eq!(c, "c");
    }

    #[test]
    fn c_strings() {
        let c: HipCStr = "abc".parse().unwrap();
        assert_eq!(c, c"abc");
        assert!("a\0b".parse::<HipCStr>().is_err());
        let nz: Vec<core::num::NonZero<u8>> =
            b"xy".iter().map(|&b| b.try_into().unwrap()).collect();
        assert_eq!(TinyCStr::from(nz), c"xy");
        assert_eq!(String::try_from(c.clone()).unwrap(), "abc");
        assert_eq!(&*Box::<core::ffi::CStr>::from(c.clone()), c"abc");
        let v = HipCStr::from_vec_with_nul(b"z\0".to_vec()).unwrap();
        assert_eq!(v, c"z");
        assert_eq!(
            // SAFETY: no NUL
            unsafe { SmallCStr::from_vec_unchecked(b"q".to_vec()) },
            c"q"
        );
    }

    #[test]
    #[cfg(feature = "std")]
    fn os_strings_and_paths() {
        use std::ffi::OsStr;
        use std::fmt::Write as _;
        use std::path::Path;

        let mut o: HipOsStr = ["a", "b"].iter().map(OsStr::new).collect();
        write!(o, "{}", 1).unwrap();
        assert_eq!(o, OsStr::new("ab1"));
        assert_eq!(String::try_from(o.clone()).unwrap(), "ab1");
        assert_eq!(o.clone().into_encoded_bytes(), b"ab1");
        let shared = o.clone();
        o.make_ascii_uppercase();
        assert_eq!(
            (o.as_os_str(), shared.as_os_str()),
            (OsStr::new("AB1"), OsStr::new("ab1"))
        );
        o.make_ascii_lowercase();
        assert_eq!(o, shared);

        let mut p: SmallPath = ["/usr", "lib"].iter().collect();
        assert_eq!(p, Path::new("/usr/lib"));
        p.extend(["x.tar"]);
        assert!(p.add_extension("gz"));
        assert_eq!(p, Path::new("/usr/lib/x.tar.gz"));
        assert!(p.set_extension("zst"));
        p.set_file_name("y");
        assert_eq!(p, Path::new("/usr/lib/y"));
        assert_eq!((&p).into_iter().count(), 4);
        assert!(!HipPath::from("").pop());
        assert!(!HipPath::from("/").set_extension("x"));
        #[cfg(not(miri))] // leaks on purpose
        {
            let leaked: &'static mut Path = TinyPath::from("leak").leak();
            assert_eq!(leaked, Path::new("leak"));
        }
    }

    #[test]
    #[cfg(feature = "std")]
    fn io_write() {
        use std::io::Write as _;
        let mut b = TinyBytes::new();
        write!(b, "{}-{}", 1, 2).unwrap();
        b.flush().unwrap();
        assert_eq!(b, b"1-2");
    }
}

/// One call per new std-parity method not reached by the other tests (most
/// are otherwise only exercised by doctests, which coverage does not count).
mod parity_coverage {
    use alloc::boxed::Box;
    use alloc::format;
    use core::borrow::BorrowMut;

    use super::*;

    #[test]
    fn byte_methods() {
        let mut b = TinyBytes::from_fn(4, |i| u8::try_from(i).expect("fits in four"));
        assert_eq!(b, [0, 1, 2, 3]);
        *b.insert_mut(0, 9) += 1;
        *b.push_mut(7) += 1;
        assert_eq!(b, [10, 0, 1, 2, 3, 8]);
        b.retain_mut(|x| {
            *x += 1;
            *x % 2 == 1
        });
        assert_eq!(b, [11, 1, 3, 9]);
        let mut d = SmallBytes::from(b"aAbBbc");
        d.dedup_by_key(|x| x.to_ascii_lowercase());
        assert_eq!(d, b"abc");
        let mut d = HipBytes::from(b"aab");
        d.dedup_by(|a, b| a == b);
        assert_eq!(d, b"ab");
        let mut n = 0;
        d.resize_with(4, || {
            n += 1;
            n
        });
        assert_eq!(d, [b'a', b'b', 1, 2]);
        d.resize_with(1, || 0);
        assert_eq!(d, b"a");
        assert_eq!(&*Box::<[u8]>::from(HipBytes::from(b"xy")), b"xy");

        let mut s = HipBytes::from(b"abcdef");
        let mut sp = s.splice(1..4, *b"X");
        assert_eq!(sp.next_back(), Some(b'd'));
        assert!(format!("{sp:?}").contains("Splice"));
        drop(sp);
        assert_eq!(s, b"aXef");
        let d = s.drain(..1);
        assert!(format!("{d:?}").contains("Drain"));
        drop(d);
        let e = s.extract_if(.., |_| false);
        assert!(format!("{e:?}").contains("ExtractIf"));
        drop(e);
        let it = s.clone().into_iter();
        assert!(format!("{it:?}").contains("IntoIter"));
        assert_eq!(it.clone().rev().collect::<Vec<_>>(), b"feX");
    }

    #[test]
    fn mutable_traits() {
        let mut b = HipBytes::from(b"ab");
        <HipBytes as AsMut<[u8]>>::as_mut(&mut b)[0] = b'x';
        <HipBytes as BorrowMut<[u8]>>::borrow_mut(&mut b)[1] = b'y';
        assert_eq!(b, b"xy");
        let mut s = HipStr::from("ab");
        BorrowMut::<str>::borrow_mut(&mut s).make_ascii_uppercase();
        (*s).make_ascii_lowercase();
        assert_eq!(s, "ab");
        assert_eq!(HipStr::from(&String::from("s")), "s");
        assert_eq!(HipStr::from(String::from("m").as_mut_str()), "m");
    }

    #[test]
    #[cfg(feature = "bstr")]
    fn bstr_mutable_traits() {
        let mut b = HipBStr::from("ab");
        (*b).make_ascii_uppercase();
        <HipBStr as AsMut<::bstr::BStr>>::as_mut(&mut b)[0] = b'z';
        <HipBStr as BorrowMut<[u8]>>::borrow_mut(&mut b)[1] = b'q';
        assert_eq!(b.as_bytes(), b"zq");
    }

    #[test]
    fn string_methods() {
        let le: Vec<u8> = "hé".encode_utf16().flat_map(u16::to_le_bytes).collect();
        let be: Vec<u8> = "hé".encode_utf16().flat_map(u16::to_be_bytes).collect();
        assert_eq!(HipStr::from_utf16le(&le).unwrap(), "hé");
        assert_eq!(SmallStr::from_utf16be(&be).unwrap(), "hé");
        assert_eq!(TinyStr::from_utf16le_lossy(&le), "hé");
        assert_eq!(HipStr::from_utf16be_lossy(&be[..3]), "h\u{FFFD}");
        assert_eq!(
            HipStr::from_utf8_lossy_owned(b"a\xffb".to_vec()),
            "a\u{FFFD}b"
        );
        let mut s = HipStr::from("aéb");
        assert_eq!(s.remove(1), 'é');
        assert_eq!(&*Box::<str>::from(s.clone()), "ab");
        let d = s.drain(..);
        assert_eq!(<_ as AsRef<str>>::as_ref(&d), "ab");
        assert_eq!(<_ as AsRef<[u8]>>::as_ref(&d), b"ab");
        assert!(format!("{d:?}").contains("Drain"));
        assert_eq!(d.last(), Some('b'));
        assert!(s.is_empty());
    }

    #[test]
    #[should_panic(expected = "cannot remove a char from the end of a string")]
    fn string_remove_at_end() {
        HipStr::from("ab").remove(2);
    }

    #[test]
    #[cfg(all(feature = "std", not(miri)))] // leaks on purpose
    fn leaks() {
        let b: &'static mut [u8] = HipBytes::from(LONG.as_bytes()).leak();
        assert_eq!(b, LONG.as_bytes());
        let s: &'static mut str = SmallStr::from(LONG).leak();
        assert_eq!(s, LONG);
        let o: &'static mut std::ffi::OsStr = TinyOsStr::from(LONG).leak();
        assert_eq!(o, LONG);
    }

    #[test]
    #[cfg(feature = "std")]
    fn os_and_path_methods() {
        use std::ffi::{OsStr, OsString};
        use std::io::Write as _;
        use std::path::Path;

        let o: HipOsStr = "x".parse().unwrap();
        assert_eq!(&*Box::<OsStr>::from(o.clone()), OsStr::new("x"));
        // SAFETY: bytes from `into_encoded_bytes`
        let back =
            unsafe { SmallOsStr::from_encoded_bytes_unchecked(o.clone().into_encoded_bytes()) };
        assert_eq!(back, o);
        assert_eq!(
            HipOsStr::from(Cow::<str>::Owned(String::from("c"))),
            OsStr::new("c")
        );
        let mut cat = HipOsStr::new();
        cat.extend([OsString::from("a")]);
        cat.extend([Cow::Borrowed(OsStr::new("b"))]);
        assert_eq!(cat, OsStr::new("ab"));

        let mut p: HipPath = "/a".parse().unwrap();
        p.push("b");
        assert!(p.pop());
        assert_eq!(p, Path::new("/a"));
        assert!(!HipPath::from("").add_extension("x"));
        assert_eq!(String::try_from(p.clone()).unwrap(), "/a");
        assert_eq!(&*Box::<Path>::from(p.clone()), Path::new("/a"));
        assert_eq!(
            HipPath::from(Cow::<str>::Owned(String::from("q"))),
            Path::new("q")
        );
        assert_eq!(
            HipPath::from(Cow::<OsStr>::Owned(OsString::from("r"))),
            Path::new("r")
        );

        let mut w = HipBytes::new();
        assert_eq!(w.write(b"abc").unwrap(), 3);
        w.write_all(b"d").unwrap();
        assert_eq!(w, b"abcd");
    }

    #[test]
    #[cfg(all(feature = "std", unix))]
    fn os_and_path_non_utf8() {
        use std::os::unix::ffi::OsStrExt;
        let bad = std::ffi::OsStr::from_bytes(b"\xff");
        assert!(String::try_from(HipOsStr::from(bad)).is_err());
        assert!(String::try_from(HipPath::from(bad)).is_err());
    }
}

/// Paths the other tests miss.
mod gaps {
    use super::*;

    #[cfg(feature = "bstr")]
    #[test]
    fn bstr_accessors() {
        use ::bstr::BStr;
        let b = HipBStr::borrowed(BStr::new(b"ab"));
        assert_eq!(b.as_slice(), b"ab");
        assert_eq!(HipBStr::borrowed_bytes(b"ab"), b);
        let bytes = HipBytes::from(&b"ab"[..]);
        let as_bstr: &BStr = bytes.as_ref();
        assert_eq!(as_bstr, BStr::new(b"ab"));
    }

    #[test]
    fn cstr_from_vec_with_nul_unchecked() {
        // SAFETY: one NUL, at the end
        let c = unsafe { HipCStr::from_vec_with_nul_unchecked(b"ab\0".to_vec()) };
        assert_eq!(c.as_bytes(), b"ab");
    }

    #[test]
    fn inline_truncate_at_runtime() {
        let mut s = InlineStr::try_inline("abc").unwrap();
        s.truncate(1);
        assert_eq!(s.as_str(), "a");
        s.truncate(5);
        assert_eq!(s.as_str(), "a");
    }

    #[cfg(feature = "std")]
    #[test]
    fn from_static_at_runtime() {
        assert_eq!(SmallOsStr::from_static("ab").as_os_str(), "ab");
        assert_eq!(
            SmallPath::from_static("a/b").as_path(),
            std::path::Path::new("a/b")
        );
    }

    #[test]
    fn vec_ops_edges() {
        let mut b = HipBytes::new();
        b.retain_mut(|_| true);
        b.dedup_by(|_, _| true);
        let mut b = HipBytes::from(&b"a"[..]);
        b.dedup_by(|_, _| true);
        assert_eq!(b, &b"a"[..]);
        let mut b = HipBytes::from(&b"abc"[..]);
        let mut d = b.drain(..);
        assert_eq!(d.next(), Some(b'a'));
        assert_eq!(d.next_back(), Some(b'c'));
        assert_eq!(d.next_back(), Some(b'b'));
        assert_eq!(d.next_back(), None);
        drop(d);
        // nothing removed: no compaction to finish
        let mut b = HipBytes::from(&b"abc"[..]);
        b.dedup_by(|_, _| false);
        assert_eq!(b, &b"abc"[..]);
        // empty str drain from the back
        let mut s = HipStr::from("");
        assert_eq!(s.drain(..).next_back(), None);
    }

    #[cfg(feature = "std")]
    #[test]
    fn compact_panic_keeps_the_rest() {
        let mut b = HipBytes::from(&b"abcdef"[..]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            b.retain(|&x| {
                assert!(x != b'd', "stop");
                x != b'b'
            });
        }));
        assert!(r.is_err());
        assert_eq!(b, &b"acdef"[..]);
    }
}

/// Regressions from the soundness review.
mod review {
    use alloc::vec;

    use super::*;

    #[test]
    #[should_panic(expected = "capacity")]
    fn resize_max_on_narrowed_slice() {
        let a = HipBytes::from(vec![0u8; 100]);
        let mut b = a.slice(10..100);
        drop(a);
        // used to reserve nothing (`offset + required` wrapped), then write
        // past the buffer
        b.resize(usize::MAX, 0);
    }

    #[test]
    fn reserve_exact_does_not_double() {
        for mut b in [
            HipBytes::from(vec![1u8; 1000]),  // adopted vector
            HipBytes::from(&[1u8; 1000][..]), // thin buffer
        ] {
            b.shrink_to_fit();
            let cap = b.capacity();
            b.reserve_exact(1);
            assert!(
                b.capacity() < cap + 2 * size_of::<usize>(),
                "{cap} -> {}",
                b.capacity()
            );
            assert!(b.capacity() >= 1001);
            assert!(b.try_reserve_exact(10).is_ok());
            assert!(b.capacity() < 1011 + 2 * size_of::<usize>());
        }
        // the geometric one still doubles
        let mut b = HipBytes::from(&[1u8; 1000][..]);
        b.shrink_to_fit();
        b.reserve(1);
        assert!(b.capacity() >= 2000);
    }
}

/// The performance changes after the review.
mod perf {
    use alloc::format;

    use super::*;

    const LONG: &[u8] = b"a1b2c3d4e5f6g7h8i9j0 and more than the inline capacity";

    #[test]
    fn extract_if_unshares_once_and_lazily() {
        let shared = HipBytes::from(LONG);
        let mut b = shared.clone();
        {
            let it = b.extract_if(.., |x| x.is_ascii_digit());
            drop(it);
        }
        assert!(
            core::ptr::eq(b.as_ptr(), shared.as_ptr()),
            "not iterated: still shared"
        );
        let mut it = b.extract_if(.., |x| x.is_ascii_digit());
        assert_eq!(it.next(), Some(b'1'));
        // reads through the value while the pointer is cached
        assert!(format!("{it:?}").contains("remaining"));
        assert_eq!(it.next(), Some(b'2'));
        let rest: Vec<u8> = it.collect();
        assert_eq!(rest, b"34567890");
        assert_eq!(b, &b"abcdefghij and more than the inline capacity"[..]);
        assert_eq!(shared, LONG, "the other handle is untouched");
        // mutation through the filter, a partial run, then drop
        let mut b = HipBytes::from(LONG);
        let mut it = b.extract_if(..10, |x| {
            x.make_ascii_uppercase();
            *x == b'2'
        });
        assert_eq!(it.next(), Some(b'2'));
        drop(it);
        assert_eq!(&b[..6], b"A1Bc3d");
    }

    /// `push` writes in place when the value is inline or uniquely owned, and
    /// takes the general path (unsharing, or leaving the inline form) when it
    /// is not: the results must be the same and the other handles untouched.
    #[test]
    fn push_in_place_matches_vec() {
        let long = LONG.to_vec();

        macro_rules! check_push {
            ($ty:ident) => {{
                let cap = <$ty>::inline_capacity();

                // across the inline/heap boundary, one byte at a time
                let mut want: Vec<u8> = Vec::new();
                let mut got = <$ty>::new();
                for len in 0..=cap + 2 {
                    assert_eq!(
                        got.as_slice(),
                        want.as_slice(),
                        "{} before {len}",
                        stringify!($ty)
                    );
                    let byte = u8::try_from(len).expect("the boundary is below 256");
                    want.push(byte);
                    got.push(byte);
                }
                assert_eq!(
                    got.as_slice(),
                    want.as_slice(),
                    "{} boundary",
                    stringify!($ty)
                );

                // a unique heap value with room
                let mut want: Vec<u8> = Vec::with_capacity(64);
                let mut got = <$ty>::with_capacity(64);
                for i in 0..64u8 {
                    want.push(i);
                    got.push(i);
                }
                assert_eq!(
                    got.as_slice(),
                    want.as_slice(),
                    "{} reserved",
                    stringify!($ty)
                );

                // shared: unshares, the other handle is untouched
                let shared = <$ty>::from(&long[..]);
                let mut copy = shared.clone();
                copy.push(0xAA);
                assert_eq!(
                    shared.as_slice(),
                    long.as_slice(),
                    "{} shared",
                    stringify!($ty)
                );
                assert_eq!(copy.len(), long.len() + 1);
                assert_eq!(*copy.last().unwrap(), 0xAA);
            }};
        }
        check_push!(HipBytes);
        check_push!(SmallBytes);
        check_push!(TinyBytes);

        // an adopted vector, pushed with room left
        let mut b = HipBytes::from(long.clone());
        b.push(0xAA);
        assert_eq!(&b.as_slice()[..long.len()], long.as_slice());
        assert_eq!(*b.last().unwrap(), 0xAA);

        // a truncated heap value still owns a tail: pushing drops it. The
        // length must stay above the inline capacity, or `truncate` moves the
        // value inline and the heap arm is not reached at all.
        let mut b = HipBytes::from(long.clone());
        b.truncate(30);
        assert!(b.capacity() > b.len(), "still a heap view with room");
        b.push(0xBB);
        let mut want = long[..30].to_vec();
        want.push(0xBB);
        assert_eq!(b.as_slice(), want.as_slice(), "after truncate");

        // unique, starting at a non-zero offset: the write lands mid-buffer
        // and the slice fat pointer is rewritten
        let whole = HipBytes::from(&long[..]);
        let mut mid = whole.slice(5..long.len());
        drop(whole);
        mid.push(0xEE);
        assert_eq!(&mid.as_slice()[..long.len() - 5], &long[5..]);
        assert_eq!(*mid.last().unwrap(), 0xEE);

        // offset + len == capacity: no room after the view, so the fast path
        // must decline and grow instead of writing past the buffer
        let whole = HipBytes::from(&long[..]);
        let mut mid = whole.slice(5..long.len());
        drop(whole);
        let before = mid.as_slice().to_vec();
        mid.push(0xFF);
        let mut want = before;
        want.push(0xFF);
        assert_eq!(mid.as_slice(), want.as_slice(), "no room after the view");

        // a split-off tail shares the buffer: pushing copies it
        let mut head = HipBytes::from(&long[..]);
        let mut tail = head.split_off(5);
        tail.push(0xCC);
        assert_eq!(head.as_slice(), &long[..5]);
        assert_eq!(tail.len(), long.len() - 5 + 1);
        assert_eq!(*tail.last().unwrap(), 0xCC);

        // borrowed: pushing copies
        let mut borrowed = HipBytes::borrowed(&long[..]);
        borrowed.push(0xDD);
        assert_eq!(&borrowed.as_slice()[..long.len()], long.as_slice());
        assert_eq!(*borrowed.last().unwrap(), 0xDD);
    }

    /// The spare-capacity loop is the documented way to append without a
    /// `push` per element, and must agree with `Vec`'s.
    #[test]
    fn spare_capacity_matches_vec() {
        let source: Vec<u8> = (0..200u8).collect();
        for chunk in [1usize, 7, 32, 200] {
            let mut want: Vec<u8> = Vec::with_capacity(200);
            let mut got = HipBytes::with_capacity(200);
            for part in source.chunks(chunk) {
                let spare = got.spare_capacity_mut();
                let n = part.len().min(spare.len());
                assert_eq!(n, part.len(), "room for a {chunk}-byte chunk");
                for (slot, &byte) in spare[..n].iter_mut().zip(&part[..n]) {
                    slot.write(byte);
                }
                // SAFETY: the first `n` spare slots were just initialized
                unsafe { got.set_len(got.len() + n) };
                want.extend_from_slice(part);
            }
            assert_eq!(got.as_slice(), want.as_slice(), "chunk {chunk}");
        }
    }

    /// `extend` pushes element by element below a threshold and copies in
    /// bulk above it: both paths must agree with `Vec` at the boundary.
    #[test]
    fn extend_matches_vec_around_the_bulk_threshold() {
        let source: Vec<u8> = (0u8..=40).collect();
        for len in 0..=source.len() {
            for base in [&b""[..], b"abc", LONG] {
                let mut want = base.to_vec();
                want.extend(source[..len].iter().copied());

                let mut hip = HipBytes::from(base);
                hip.extend(source[..len].iter().copied());
                assert_eq!(hip, want.as_slice(), "Hip {base:?} {len}");

                let mut small = SmallBytes::from(base);
                small.extend(source[..len].iter());
                assert_eq!(small, want.as_slice(), "Small {base:?} {len}");

                let mut tiny = TinyBytes::from(base);
                tiny.extend(source[..len].iter().copied());
                assert_eq!(tiny, want.as_slice(), "Tiny {base:?} {len}");
            }
        }
    }

    /// The bulk path collects before touching the value: a panicking iterator
    /// leaves it unchanged (the element-by-element path would keep a prefix).
    #[cfg(feature = "std")]
    #[test]
    fn extend_is_atomic_on_panic() {
        let mut b = HipBytes::from(LONG);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            b.extend((0..100u8).inspect(|&i| {
                assert!(i < 40, "stop");
            }));
        }));
        assert!(r.is_err());
        assert_eq!(b, LONG, "nothing appended");
    }

    /// The threshold is decided by `size_hint`, which may under-report: the
    /// element-by-element path must still append everything.
    #[test]
    fn extend_with_a_lying_size_hint() {
        struct Liar(core::ops::Range<u8>);
        impl Iterator for Liar {
            type Item = u8;
            fn next(&mut self) -> Option<u8> {
                self.0.next()
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                (0, None)
            }
        }
        let mut b = HipBytes::new();
        b.extend(Liar(0..100));
        assert_eq!(b.len(), 100);
        assert_eq!(&b[..3], &[0, 1, 2]);
        assert_eq!(&b[97..], &[97, 98, 99]);

        // the other way: a hint that over-reports
        struct Boaster(core::ops::Range<u8>, usize);
        impl Iterator for Boaster {
            type Item = u8;
            fn next(&mut self) -> Option<u8> {
                self.0.next()
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                (self.1, Some(self.1))
            }
        }
        let mut b = HipBytes::new();
        b.extend(Boaster(0..3, 1000));
        assert_eq!(b, &[0, 1, 2][..], "an over-reported hint cannot add bytes");

        // nothing appended: a borrowed value stays borrowed
        let mut borrowed = HipBytes::borrowed(LONG);
        borrowed.extend(Boaster(0..0, 1000));
        assert_eq!(borrowed, LONG);
        assert!(borrowed.is_borrowed(), "appending nothing must not copy");
    }

    /// A large `extend` unshares the value and leaves the other handle alone.
    #[test]
    fn bulk_extend_unshares() {
        let shared = HipBytes::from(LONG);
        let mut b = shared.clone();
        assert_eq!(b.as_ptr(), shared.as_ptr(), "same buffer before");
        b.extend(0u8..40);
        assert_eq!(shared, LONG, "the other handle is untouched");
        assert_ne!(b.as_ptr(), shared.as_ptr(), "unshared");
        assert_eq!(b.len(), LONG.len() + 40);
        assert_eq!(&b[LONG.len()..], (0u8..40).collect::<Vec<u8>>().as_slice());
    }

    /// `dedup*` share the compaction loop with `retain`: a panicking predicate
    /// keeps the unprocessed bytes.
    #[cfg(feature = "std")]
    #[test]
    fn dedup_is_panic_safe() {
        let mut b = HipBytes::from(b"aabbccddee" as &[u8]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            b.dedup_by(|a, prev| {
                assert!(*a != b'd', "stop");
                *a == *prev
            });
        }));
        assert!(r.is_err());
        // "abc" deduplicated, then the untouched "ddee"
        assert_eq!(b, b"abcddee" as &[u8]);

        let mut b = HipBytes::from(b"aabbccddee" as &[u8]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            b.dedup_by_key(|a| {
                assert!(*a != b'd', "stop");
                *a
            });
        }));
        assert!(r.is_err());
        assert_eq!(b, b"abcddee" as &[u8]);
    }

    /// Mutating through `dedup_by`'s two references is visible, like `Vec`'s.
    #[test]
    fn dedup_by_mutations_are_visible() {
        let mut want = b"a1b2c3d4".to_vec();
        want.dedup_by(|a, prev| {
            a.make_ascii_uppercase();
            prev.make_ascii_uppercase();
            *a == *prev
        });
        let mut got = HipBytes::from(b"a1b2c3d4" as &[u8]);
        got.dedup_by(|a, prev| {
            a.make_ascii_uppercase();
            prev.make_ascii_uppercase();
            *a == *prev
        });
        assert_eq!(got, want.as_slice());

        // with a removal in between: `prev` must be the compacted position,
        // not the byte that was just read
        let mut want = b"aabbcc".to_vec();
        want.dedup_by(|a, prev| {
            a.make_ascii_uppercase();
            prev.make_ascii_uppercase();
            *a == *prev
        });
        let mut got = HipBytes::from(b"aabbcc" as &[u8]);
        got.dedup_by(|a, prev| {
            a.make_ascii_uppercase();
            prev.make_ascii_uppercase();
            *a == *prev
        });
        assert_eq!(got, want.as_slice(), "{want:?}");
    }

    /// `dedup` where the loop body never runs: the guard alone finishes it.
    #[test]
    fn dedup_guard_only_path() {
        let mut b = HipBytes::from(b"abcc" as &[u8]);
        b.dedup();
        assert_eq!(b, b"abc" as &[u8]);

        let mut s = HipStr::from("abcc");
        s.retain(|c| c != 'c');
        assert_eq!(s, "ab");
    }

    /// A panic on the very first `dedup_by` comparison (guard delta of one).
    #[cfg(feature = "std")]
    #[test]
    fn dedup_panic_on_the_first_byte() {
        let mut b = HipBytes::from(b"aabcd" as &[u8]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            b.dedup_by(|_, _| panic!("stop"));
        }));
        assert!(r.is_err());
        // the panic comes before anything was compacted (`read == write`), so
        // the value is untouched
        assert_eq!(b, b"aabcd" as &[u8]);
    }

    /// `retain_mut` panics with `read == write`: the guard makes no move, so
    /// the value is the processed prefix followed by the untouched tail.
    #[cfg(feature = "std")]
    #[test]
    fn retain_mut_panic_at_the_first_byte() {
        let mut b = HipBytes::from(b"abcdef" as &[u8]);
        let r = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            b.retain_mut(|_| panic!("stop"));
        }));
        assert!(r.is_err());
        assert_eq!(b, b"abcdef" as &[u8], "nothing processed, nothing moved");
    }

    /// `str::retain` takes an ASCII shortcut: it must still agree with
    /// `String::retain`, multibyte and four-byte characters included.
    #[test]
    fn string_retain_matches_std() {
        let samples = [
            "",
            "abc",
            "é a é b",
            "𝄞x𝄞y",
            "a𝄞é b𝄞é",
            "aébéc",
            "aaa",
            "日本語 and ascii",
            "a𝄞b𝄞c𝄞",
        ];
        for sample in samples {
            for mask in [0x1u32, 0x2, 0x4, 0x7f, 0xff] {
                let mut want = String::from(sample);
                want.retain(|c| (c as u32) & mask != 0);
                let mut got = HipStr::from(sample);
                got.retain(|c| (c as u32) & mask != 0);
                assert_eq!(got, want, "{sample:?} with mask {mask:#x}");
            }
            // keep everything, drop everything
            for keep in [true, false] {
                let mut want = String::from(sample);
                want.retain(|_| keep);
                let mut got = HipStr::from(sample);
                got.retain(|_| keep);
                assert_eq!(got, want, "{sample:?} keep={keep}");
            }
        }
    }

    #[test]
    fn extract_if_inline_moved_iterator() {
        // inline bytes live in the value: moving the iterator (retagging its
        // borrow) between calls must not invalidate anything
        let mut b = HipBytes::from(b"a1b2c3");
        let mut it = b.extract_if(.., |x| x.is_ascii_digit());
        assert_eq!(it.next(), Some(b'1'));
        let moved = it;
        let rest: Vec<u8> = moved.collect();
        assert_eq!(rest, b"23");
        assert_eq!(b, b"abc");
        let mut s = HipStr::from("aéb");
        s.retain(|c| c != 'é');
        assert_eq!(s, "ab");
    }

    #[test]
    fn string_retain_unshares_once() {
        let shared = HipStr::from("héllo wörld, longer than the inline capacity");
        let mut s = shared.clone();
        s.retain(|c| c.is_ascii());
        assert_eq!(s, "hllo wrld, longer than the inline capacity");
        assert_eq!(shared, "héllo wörld, longer than the inline capacity");
    }

    #[allow(clippy::cast_possible_truncation, reason = "wrapping pattern")]
    fn bytes(n: usize) -> Vec<u8> {
        (0..n).map(|i| i as u8).collect()
    }

    #[test]
    fn into_vec_copies_only_the_view() {
        // shared, shortened view: a copy of the view
        let big = SmallBytes::from(bytes(1000));
        let mut s = big.clone();
        s.truncate(100);
        let v = Vec::from(s);
        assert_eq!(v, bytes(100));
        assert_eq!(v.capacity(), 100, "only the view copied");
        // unique adopted vector (3 words): O(1), truncated
        let mut vec = bytes(1000);
        vec.reserve(24);
        let ptr = vec.as_ptr();
        let mut s = HipBytes::from(vec);
        s.truncate(100);
        let v = Vec::from(s);
        assert_eq!((v.as_ptr(), v.len()), (ptr, 100));
        // a 2-word value copies vectors into a thin buffer: a copy back
        let mut s = SmallBytes::from(bytes(1000));
        s.truncate(100);
        assert_eq!(Vec::from(s).capacity(), 100);
        // unique thin buffer (wide, tiny): a copy of the elements only
        let mut w = HipBytes::from(&bytes(1000)[..]);
        w.truncate(100);
        assert_eq!(Vec::from(w).capacity(), 100);
        let t = TinyBytes::from(&bytes(1000)[..]);
        assert_eq!(Vec::from(t), bytes(1000));
        let t = TinyBytes::from(bytes(1000));
        assert_eq!(Vec::from(t), bytes(1000));
    }

    #[test]
    fn split_off_shares_wide_buffers() {
        let mut b = HipBytes::from(bytes(1000));
        let base = b.as_ptr();
        let tail = b.split_off(10);
        assert_eq!(tail.as_ptr(), base.wrapping_add(10), "O(1), shared");
        assert_eq!(tail, &bytes(1000)[10..]);
        assert_eq!(b, &bytes(10)[..]);
        let mut s = HipStr::from("é".repeat(100));
        let tail = s.split_off(100);
        assert_eq!(tail, "é".repeat(50));
        assert_eq!(s, "é".repeat(50));
        // the unique backend cannot share: copies
        let mut u =
            crate::hip::Hip::<crate::enc::Bytes, crate::repr::Wide<'_, Unique>>::from(bytes(1000));
        let tail = u.split_off(500);
        assert_eq!(tail, &bytes(1000)[500..]);
        // small and tiny: copies
        let mut sm = SmallBytes::from(bytes(100));
        assert_eq!(sm.split_off(40), &bytes(100)[40..]);
        assert_eq!(sm, &bytes(40)[..]);
    }

    #[test]
    fn shrink_unique_in_place() {
        // thin buffer
        let mut b = HipBytes::with_capacity(1000);
        b.extend_from_slice(&bytes(600));
        b.shrink_to_fit();
        assert!(b.capacity() < 600 + size_of::<usize>());
        assert_eq!(b, &bytes(600)[..]);
        // adopted vector
        let mut v = bytes(600);
        v.reserve_exact(400);
        let mut b = HipBytes::from(v);
        b.shrink_to(700);
        assert!((700..1000).contains(&b.capacity()), "{}", b.capacity());
        b.shrink_to_fit();
        assert_eq!(b.capacity(), 600);
        // narrowed wide slice: moved to the front, then shrunk
        let whole = HipBytes::from(bytes(1000));
        let mut w = whole.slice(100..700);
        drop(whole);
        w.shrink_to_fit();
        assert_eq!(w.capacity(), 600);
        assert_eq!(w, &bytes(700)[100..]);
        // small view, tiny
        let mut sm = SmallBytes::from(bytes(1000));
        sm.truncate(600);
        sm.shrink_to_fit();
        assert!(sm.capacity() < 600 + size_of::<usize>());
        let mut t = TinyBytes::with_capacity(1000);
        t.extend_from_slice(&bytes(600));
        t.shrink_to_fit();
        assert!(t.capacity() < 600 + size_of::<usize>());
        assert_eq!(t, &bytes(600)[..]);
    }

    #[test]
    fn shrink_shared() {
        // the whole buffer: left alone
        for mut b in [
            HipBytes::from(bytes(1000)),
            HipBytes::from(&bytes(1000)[..]),
        ] {
            b.reserve(0);
            let other = b.clone();
            b.shrink_to_fit();
            assert!(core::ptr::eq(b.as_ptr(), other.as_ptr()), "still shared");
        }
        let t = TinyBytes::from(bytes(1000));
        let mut t2 = t.clone();
        t2.shrink_to_fit();
        assert!(core::ptr::eq(t.as_ptr(), t2.as_ptr()));
        // part of it: copied, so that the rest may be freed
        let whole = HipBytes::from(bytes(1000));
        let mut part = whole.slice(100..700);
        part.shrink_to_fit();
        assert!(!core::ptr::eq(
            part.as_ptr(),
            whole.as_ptr().wrapping_add(100)
        ));
        assert_eq!(part.capacity(), 600);
        assert_eq!(part, &bytes(700)[100..]);
        let big = SmallBytes::from(bytes(1000));
        let mut sm = big.clone();
        sm.truncate(600);
        sm.shrink_to_fit();
        assert!(!core::ptr::eq(sm.as_ptr(), big.as_ptr()));
        assert_eq!(sm, &bytes(600)[..]);
    }
}

/// Conversions to std's owned types: they must reuse the buffer where std's
/// type can adopt it, and validate where std validates.
mod std_conversions {
    use super::*;

    #[test]
    fn string_bytes_are_boxed_and_adopted() {
        use alloc::string::String;

        let long = "a string long enough for the heap, with padding";

        // a thin heap has its bytes after a header: the conversion copies
        let thin = HipStr::from(long);
        let boxed: alloc::boxed::Box<[u8]> = thin.into();
        assert_eq!(&*boxed, long.as_bytes());

        // an adopted `String` buffer is handed over, not copied
        let s = HipStr::from(String::from(long));
        let ptr = s.as_ptr();
        let boxed: alloc::boxed::Box<[u8]> = s.into();
        assert_eq!(&*boxed, long.as_bytes());
        assert_eq!(boxed.as_ptr(), ptr, "the adopted buffer is reused");
    }

    #[test]
    fn string_from_bytes_validates_and_adopts() {
        use alloc::string::String;

        let long = "a string long enough for the heap, with padding";

        // an adopted `Vec` buffer is handed over, not copied
        let b = HipBytes::from(Vec::from(long.as_bytes()));
        let ptr = b.as_ptr();
        let s = String::try_from(b).unwrap();
        assert_eq!(s, long);
        assert_eq!(s.as_ptr(), ptr, "the adopted buffer is reused");

        // a thin heap is copied, and the result is still right
        let thin = HipBytes::from(long.as_bytes());
        assert_eq!(String::try_from(thin).unwrap(), long);

        let bad = HipBytes::from(&b"ok\xff\xfe"[..]);
        let err = String::try_from(bad).unwrap_err();
        assert_eq!(err.reason().valid_up_to(), 2);
        assert_eq!(err.into_source().as_slice(), b"ok\xff\xfe");
    }

    #[cfg(feature = "bstr")]
    #[test]
    fn bstr_to_shared_and_boxed_slices() {
        use crate::HipBStr;

        let data: Vec<u8> = (0..64u8).collect();
        let b = HipBStr::from(data.as_slice());

        let boxed: alloc::boxed::Box<[u8]> = b.clone().into();
        assert_eq!(&*boxed, data.as_slice());

        let shared: alloc::sync::Arc<[u8]> = b.clone().into();
        assert_eq!(&*shared, data.as_slice());

        let local: alloc::rc::Rc<[u8]> = b.into();
        assert_eq!(&*local, data.as_slice());
    }
}

mod ordering {
    // These tests compare hipstr's stable sorts against `Vec`'s stable ones:
    // using `sort_unstable` (which the lint prefers for primitives) would
    // defeat the point, and `sort_by` with an explicit comparator is itself
    // one of the methods under test.
    #![expect(
        clippy::stable_sort_primitive,
        clippy::unnecessary_sort_by,
        reason = "the stability and the comparator are what these tests check"
    )]

    use super::*;

    /// The "which of these equals survives" question: `dedup_by` keeps the
    /// *first* element of each run, like `Vec`. Byte equality alone cannot see
    /// it, so the value carries a payload the predicate ignores (low nibble).
    #[test]
    fn dedup_keeps_the_first_of_equal_runs() {
        let data = [0x01u8, 0x02, 0x03, 0x14, 0x15, 0x26, 0x37];
        let firsts = [0x01u8, 0x14, 0x26, 0x37];

        let mut want = data.to_vec();
        want.dedup_by(|a, b| *a >> 4 == *b >> 4);
        let mut got = HipBytes::from(&data[..]);
        got.dedup_by(|a, b| *a >> 4 == *b >> 4);
        assert_eq!(got, want.as_slice(), "agrees with Vec::dedup_by");
        assert_eq!(got.as_slice(), &firsts, "the first of each run survives");

        let mut got = HipBytes::from(&data[..]);
        got.dedup_by_key(|a| *a >> 4);
        assert_eq!(got.as_slice(), &firsts, "same for dedup_by_key");

        // every size
        let mut small = SmallBytes::from(&data[..]);
        small.dedup_by(|a, b| *a >> 4 == *b >> 4);
        assert_eq!(small.as_slice(), &firsts);
        let mut tiny = TinyBytes::from(&data[..]);
        tiny.dedup_by_key(|a| *a >> 4);
        assert_eq!(tiny.as_slice(), &firsts);

        // a borrowed start (the payload must be heap-sized to borrow):
        // deduplicating it has to copy first, leaving the source alone
        let source: Vec<u8> = data.iter().copied().cycle().take(60).collect();
        let mut want = source.clone();
        want.dedup_by(|a, b| *a >> 4 == *b >> 4);
        let mut borrowed = HipBytes::borrowed(&source[..]);
        assert!(borrowed.is_borrowed());
        borrowed.dedup_by(|a, b| *a >> 4 == *b >> 4);
        assert_eq!(borrowed, want.as_slice());
        assert_eq!(
            source,
            data.iter().copied().cycle().take(60).collect::<Vec<u8>>()
        );
        assert!(!borrowed.is_borrowed(), "copied to compact");
    }

    /// The predicate receives `(current, previous)`, in that order: a swap
    /// changes the answer. A symmetric closure cannot see the difference.
    #[test]
    fn dedup_by_passes_current_then_previous() {
        let mut got = HipBytes::from(&[1u8, 2][..]);
        got.dedup_by(|a, prev| *a == 2 && *prev == 1);
        assert_eq!(got.as_slice(), &[1], "the pair compares equal");

        // the swapped reading would keep both
        let mut got = HipBytes::from(&[1u8, 2][..]);
        got.dedup_by(|a, prev| *a == 1 && *prev == 2);
        assert_eq!(got.as_slice(), &[1, 2], "not equal under the other order");
    }

    /// Stable sorts keep elements with equal keys in their original order.
    /// `Vec`'s stable sort is the reference.
    ///
    /// The payload has to be long enough to matter: under 20 elements std's
    /// *unstable* sort is an insertion sort, which never reorders equals, so a
    /// short sample would pass for an unstable implementation too.
    #[test]
    fn stable_sorts_preserve_the_order_of_equals() {
        // 64 bytes, four keys, payload in the low nibble, shuffled by a fixed
        // permutation so equal keys are not adjacent
        let data: Vec<u8> = (0..64u8).map(|i| ((i % 4) << 4) | (i & 0x0f)).collect();

        let mut want = data.clone();
        want.sort_by_key(|b| b >> 4);
        let mut got = HipBytes::from(data.clone());
        got.sort_by_key(|b| b >> 4);
        assert_eq!(got, want.as_slice(), "sort_by_key");
        assert_eq!(got.as_slice(), &want, "stable: equal keys keep their order");

        let mut got = HipBytes::from(data.clone());
        got.sort_by(|a, b| (a >> 4).cmp(&(b >> 4)));
        assert_eq!(got.as_slice(), want.as_slice(), "sort_by");

        let mut got = HipBytes::from(data.clone());
        got.sort_by_cached_key(|b| b >> 4);
        assert_eq!(got.as_slice(), want.as_slice(), "sort_by_cached_key");

        // an unstable sort may reorder equals, so only the keys are pinned
        let mut got = HipBytes::from(data.clone());
        got.sort_unstable_by_key(|b| b >> 4);
        assert!(got.is_sorted_by_key(|b| b >> 4));
        assert_eq!(
            got.as_slice().iter().map(|b| b >> 4).collect::<Vec<u8>>(),
            want.as_slice().iter().map(|b| b >> 4).collect::<Vec<u8>>()
        );

        // the full sort has no ties: every byte compares
        let mut got = HipBytes::from(data.clone());
        got.sort();
        let mut want_all = data;
        want_all.sort();
        assert_eq!(got, want_all.as_slice());
    }

    /// Sorting goes through the copy-on-write `DerefMut`: a clone is untouched.
    /// The payload must be heap-sized (above the inline capacity), or both
    /// handles keep their own inline buffer and there is nothing to share.
    #[test]
    fn sort_unshares_the_value() {
        let mut data: Vec<u8> = (0..64u8).rev().collect();
        let shared = HipBytes::from(data.clone());
        assert!(!shared.is_inline(), "heap value, so the clone shares");
        let mut copy = shared.clone();
        assert_eq!(copy.as_ptr(), shared.as_ptr(), "same buffer before");

        copy.sort();
        data.sort();
        assert_eq!(copy.as_slice(), data.as_slice());
        assert_eq!(
            shared.as_slice(),
            data.iter().rev().copied().collect::<Vec<u8>>().as_slice()
        );
        assert_ne!(copy.as_ptr(), shared.as_ptr(), "unshared");

        // and a borrowed value is copied the same way
        let borrowed_source: Vec<u8> = (0..64u8).rev().collect();
        let mut borrowed = HipBytes::borrowed(&borrowed_source[..]);
        borrowed.sort_unstable();
        assert_eq!(borrowed.as_slice(), data.as_slice());
        assert_eq!(borrowed_source, (0..64u8).rev().collect::<Vec<u8>>());
    }

    /// Searches over duplicates agree with the slice's, including where the
    /// boundary lands.
    #[test]
    fn searches_agree_with_slice() {
        let data = [1u8, 2, 2, 2, 3, 5, 5, 8];
        let b = HipBytes::from(&data[..]);
        for needle in 0u8..=9 {
            // the index is not specified among duplicates, so assert what the
            // result means instead of asserting the index itself
            match b.binary_search(&needle) {
                Ok(i) => assert_eq!(b[i], needle, "found index holds the needle"),
                Err(i) => assert_eq!(
                    i,
                    b.partition_point(|&x| x < needle),
                    "insertion point for {needle}"
                ),
            }
            assert_eq!(
                b.binary_search(&needle).is_ok(),
                data.binary_search(&needle).is_ok()
            );
            assert_eq!(
                b.partition_point(|&x| x < needle),
                data.partition_point(|&x| x < needle),
                "partition_point({needle})"
            );
            assert_eq!(
                b.binary_search_by(|x| x.cmp(&needle)).is_ok(),
                data.binary_search(&needle).is_ok()
            );
            assert_eq!(
                b.binary_search_by_key(&needle, |x| *x).is_ok(),
                data.binary_search(&needle).is_ok()
            );
        }
        assert!(b.is_sorted());
        assert!(b.is_sorted_by(|x, y| x <= y));
        assert_eq!(b.is_sorted_by_key(|x| *x), data.is_sorted_by_key(|x| *x));

        let unsorted = HipBytes::from(&[2u8, 1][..]);
        assert!(!unsorted.is_sorted());
        assert!(!unsorted.is_sorted_by(|x, y| x <= y));
        assert!(!unsorted.is_sorted_by_key(|x| *x));
    }

    /// `select_nth_unstable_by` only guarantees what is at `n`; the partitions
    /// are checked by their properties, not by their order.
    #[test]
    fn select_nth_puts_the_right_element_at_n() {
        let data: Vec<u8> = alloc::vec![0x31, 0x12, 0x21, 0x13, 0x22, 0x11, 0x33];
        let mut sorted = data.clone();
        sorted.sort();

        for n in 0..data.len() {
            let mut got = HipBytes::from(data.clone());
            let shared = got.clone();
            let (lower, nth, upper) = got.select_nth_unstable_by(n, u8::cmp);
            assert_eq!(*nth, sorted[n], "element at {n}");
            assert!(lower.iter().all(|&x| x <= sorted[n]), "lower at {n}");
            assert!(upper.iter().all(|&x| x >= sorted[n]), "upper at {n}");

            let mut all: Vec<u8> = lower
                .iter()
                .chain(core::iter::once(&*nth))
                .chain(upper.iter())
                .copied()
                .collect();
            all.sort();
            assert_eq!(all, sorted, "the multiset is preserved at {n}");

            // the value itself holds the permutation, and the clone it shared
            // its buffer with is untouched
            assert_eq!(got.as_slice()[n], sorted[n]);
            assert_eq!(shared.as_slice(), data.as_slice(), "unshared");
        }
    }
}

/// Borrowing iterators (`drain`, `splice`, `extract_if`, `String`-style
/// `drain`) over every representation, inline and heap, moved between calls.
///
/// Inline bytes live in the value itself, so a pointer cached by an iterator
/// is invalidated when the iterator (holding `&mut` to the value) is moved:
/// Miri reports that as undefined behaviour. Run under Miri.
mod moved_iterators {
    use alloc::borrow::ToOwned;
    use alloc::vec;

    use super::*;

    const SHORT: &[u8] = b"a1b2c3";
    const LONG: &[u8] = b"a1b2c3 and enough bytes to be on the heap, every size";

    /// Advances once, moves the iterator through a function, then finishes.
    fn step_move_finish<I: Iterator>(mut it: I) -> (Option<I::Item>, Vec<I::Item>) {
        let first = it.next();
        let moved = core::convert::identity(it);
        (first, moved.collect())
    }

    macro_rules! bytes_case {
        ($name:ident, $t:ty) => {
            #[test]
            fn $name() {
                for src in [SHORT, LONG] {
                    let expected_rest: Vec<u8> = src
                        .iter()
                        .copied()
                        .filter(|b| !b.is_ascii_digit())
                        .collect();

                    let mut b = <$t>::from(src);
                    let (first, rest) = step_move_finish(b.extract_if(.., |x| x.is_ascii_digit()));
                    assert_eq!(first, Some(b'1'));
                    assert_eq!(rest, b"23");
                    assert_eq!(b, &expected_rest[..]);

                    let mut b = <$t>::from(src);
                    let (first, rest) = step_move_finish(b.drain(1..4));
                    assert_eq!((first, rest), (Some(b'1'), vec![b'b', b'2']));
                    assert_eq!(&b[..3], b"ac3");

                    let mut b = <$t>::from(src);
                    let (first, rest) = step_move_finish(b.splice(0..2, *b"XYZ"));
                    assert_eq!((first, rest), (Some(b'a'), vec![b'1']));
                    assert_eq!(&b[..5], b"XYZb2");

                    // shared: unshared by the iterator, the other handle intact
                    let a = <$t>::from(src);
                    let mut b = a.clone();
                    let _ = step_move_finish(b.extract_if(.., |x| x.is_ascii_digit()));
                    assert_eq!(a, src);
                    assert_eq!(b, &expected_rest[..]);
                }
            }
        };
    }

    bytes_case!(hip_byt, HipBytes<'_>);
    bytes_case!(small_byt, SmallBytes<'_>);
    bytes_case!(tiny_byt, TinyBytes);

    macro_rules! str_case {
        ($name:ident, $t:ty) => {
            #[test]
            fn $name() {
                for src in ["aéb", "aéb and enough text to be on the heap, every size"] {
                    let mut s = <$t>::from(src);
                    let (first, rest) = step_move_finish(s.drain(1..4));
                    assert_eq!((first, rest), (Some('é'), vec!['b']));
                    assert_eq!(s, src[..1].to_owned() + &src[4..]);
                }
            }
        };
    }

    str_case!(hip_str, HipStr<'_>);
    str_case!(small_str, SmallStr<'_>);
    str_case!(tiny_str, TinyStr);
}

/// The values the library builds in place (case mapping, replacement,
/// UTF-16 decoding) against std's `String`, on inputs that change length,
/// depend on context, or are invalid.
#[cfg(feature = "str")]
mod built_like_std {
    use alloc::string::String;
    use alloc::vec::Vec;

    use crate::enc::Str;
    use crate::hip::Hip;

    const CASES: &[&str] = &[
        "",
        "abc",
        "ABC def",
        "a string long enough for the heap of every representation, 64 B",
        "ß straße STRASSE",
        "İstanbul ıi",
        "ﬁ ﬂ ŉ ǰ",
        "Σ",
        "ΑΣ",
        "ΑΣ Α",
        "ΑΣ.",
        "ὈΔΥΣΣΕΎΣ",
        "aΣb",
        "Σa",
        "ǅ ǈ ǋ ǲ",
        "ᲀ Ⴀ ⴀ",
        "Ünïcödé text, long enough for the heap of every representation",
    ];

    fn units_cases() -> Vec<Vec<u16>> {
        let mut cases: Vec<Vec<u16>> = CASES.iter().map(|s| s.encode_utf16().collect()).collect();
        cases.extend([
            alloc::vec![0xD800],
            alloc::vec![0xDC00],
            alloc::vec![0x61, 0xD800],
            alloc::vec![0xD800, 0x61],
            alloc::vec![0xDC00, 0xD800],
            alloc::vec![0xD834, 0xDD1E, 0x6D, 0xDD1E, 0x69, 0xD834],
        ]);
        cases
    }

    fn check<R: crate::repr::ReprOps<'static>>() {
        for &s in CASES {
            let h = Hip::<Str, R>::from(s);
            assert_eq!(h.to_lowercase(), s.to_lowercase(), "{s:?}");
            assert_eq!(h.to_uppercase(), s.to_uppercase(), "{s:?}");
            #[cfg(feature = "hip")]
            {
                assert_eq!(h.replace(' ', "__"), s.replace(' ', "__"), "{s:?}");
                assert_eq!(h.replacen('a', "", 1), s.replacen('a', "", 1), "{s:?}");
            }
        }
        for units in units_cases() {
            let want = String::from_utf16(&units);
            let got = Hip::<Str, R>::from_utf16(&units);
            assert_eq!(got.as_ref().ok().map(Hip::as_inner), want.as_deref().ok());
            assert_eq!(got.is_err(), want.is_err());
            let lossy = Hip::<Str, R>::from_utf16_lossy(&units);
            assert_eq!(lossy, String::from_utf16_lossy(&units));

            let le: Vec<u8> = units.iter().flat_map(|u| u.to_le_bytes()).collect();
            let be: Vec<u8> = units.iter().flat_map(|u| u.to_be_bytes()).collect();
            for cut in [le.len(), le.len().saturating_sub(1)] {
                let (le, be) = (&le[..cut], &be[..cut]);
                let want = String::from_utf16le(le);
                let got = Hip::<Str, R>::from_utf16le(le);
                assert_eq!(got.as_ref().ok().map(Hip::as_inner), want.as_deref().ok());
                assert_eq!(got.is_err(), want.is_err());
                let want = String::from_utf16be(be);
                let got = Hip::<Str, R>::from_utf16be(be);
                assert_eq!(got.as_ref().ok().map(Hip::as_inner), want.as_deref().ok());
                assert_eq!(got.is_err(), want.is_err());
                assert_eq!(
                    Hip::<Str, R>::from_utf16le_lossy(le),
                    String::from_utf16le_lossy(le)
                );
                assert_eq!(
                    Hip::<Str, R>::from_utf16be_lossy(be),
                    String::from_utf16be_lossy(be)
                );
            }
        }
    }

    #[cfg(feature = "hip")]
    #[test]
    fn wide() {
        check::<crate::repr::Wide<'static, crate::Arc>>();
    }

    #[cfg(feature = "small")]
    #[test]
    fn small() {
        check::<crate::repr::Small<'static, crate::Rc>>();
    }

    #[cfg(feature = "tiny")]
    #[test]
    fn tiny() {
        check::<crate::repr::Tiny<crate::Unique>>();
    }
}

/// An owned std value (vector, string, …) that fits inline is stored inline,
/// never adopted: its buffer is freed, whatever its spare capacity. One byte
/// more goes to the heap (adopted by Wide, copied to a thin buffer
/// otherwise).
mod short_owned_is_inline {
    use alloc::borrow::Cow;
    use alloc::boxed::Box;
    use alloc::string::String;

    use crate::enc::{Bytes, Encoding, Str};
    use crate::hip::Hip;
    use crate::repr::{HeapKind, Kind};

    fn kind<'a, E: Encoding, R: crate::repr::ReprOps<'a>>(h: &Hip<E, R>) -> Kind {
        h.repr().kind()
    }

    fn check<R: crate::repr::ReprOps<'static>>() {
        let cap = R::INLINE_CAPACITY;
        let heap = if R::ADOPTS_VEC {
            Kind::Heap(HeapKind::Vec)
        } else {
            Kind::Heap(HeapKind::Thin)
        };
        for (len, want) in [
            (0, Kind::Inline),
            (3, Kind::Inline),
            (cap, Kind::Inline),
            (cap + 1, heap),
        ] {
            let text = "x".repeat(len);
            // spare capacity: a short string with a large buffer
            let mut roomy = String::with_capacity(len + 200);
            roomy.push_str(&text);

            let values: [Hip<Str, R>; 5] = [
                Hip::from(text.clone()),
                Hip::from(roomy.clone()),
                Hip::from(text.clone().into_boxed_str()),
                Hip::from(Cow::<str>::Owned(roomy.clone())),
                Hip::from(roomy.clone().into_boxed_str().into_string()),
            ];
            for h in &values {
                assert_eq!(
                    (h.as_inner().len(), kind(h)),
                    (len, want),
                    "string of {len}"
                );
            }

            let bytes: [Hip<Bytes, R>; 3] = [
                Hip::from(text.clone().into_bytes()),
                Hip::from(roomy.clone().into_bytes()),
                Hip::from(Box::<[u8]>::from(text.as_bytes())),
            ];
            for h in &bytes {
                assert_eq!((h.as_inner().len(), kind(h)), (len, want), "bytes of {len}");
            }

            // the library's own temporaries (non-ASCII case mapping, which
            // still adopts std's `String`)
            let upper = "é".repeat(len / 2);
            let h = Hip::<Str, R>::from(upper.as_str()).to_uppercase();
            let want = if upper.len() <= cap {
                Kind::Inline
            } else {
                heap
            };
            assert_eq!(kind(&h), want, "to_uppercase of {}", upper.len());
        }
    }

    #[cfg(feature = "hip")]
    #[test]
    fn wide() {
        check::<crate::repr::Wide<'static, crate::Arc>>();
        check::<crate::repr::Wide<'static, crate::Unique>>();
    }

    #[cfg(feature = "small")]
    #[test]
    fn small() {
        check::<crate::repr::Small<'static, crate::Rc>>();
    }

    #[cfg(feature = "tiny")]
    #[test]
    fn tiny() {
        check::<crate::repr::Tiny<crate::Arc>>();
    }
}

#[cfg(all(feature = "std", feature = "hip", feature = "tiny", feature = "str"))]
mod tiny_shared_conversion {
    use std::sync::{Arc as StdArc, Barrier};
    use std::thread;

    use super::*;

    /// Converting a shared heap value to `Tiny` must not touch the shared
    /// header: the length is already the view's length. Under Miri this
    /// catches the old in-place write to `header.len` (a data race when
    /// another handle reads it).
    #[test]
    fn converting_shared_heap_to_tiny_does_not_write_the_shared_header() {
        let source = HipStr::from(LONG);
        let reader = source.clone();
        let barrier = StdArc::new(Barrier::new(2));
        let reader_barrier = StdArc::clone(&barrier);
        let handle = thread::spawn(move || {
            reader_barrier.wait();
            // `String::from` copies through the owner's `len` field (see
            // `Owner::as_slice`): this is the conflicting read on the old
            // code, while the main thread converts a shared clone to `Tiny`.
            assert_eq!(String::from(reader.clone()), LONG);
            drop(reader);
        });
        barrier.wait();
        let tiny: TinyStr = source.to_converted();
        assert_eq!(tiny, LONG);
        handle.join().unwrap();
        assert_eq!(source, LONG);
    }

    /// The sharing itself must stay zero-copy: the fix must not start copying
    /// shared values when the target can reuse the full buffer.
    #[test]
    fn converting_shared_heap_to_tiny_shares_the_buffer() {
        let source = HipStr::from(LONG);
        let ptr = source.as_ptr();
        let kept = source.clone();
        let mut tiny: TinyStr = source.to_converted();
        assert_eq!(tiny, LONG);
        assert_eq!(tiny.as_ptr(), ptr);
        assert_eq!(kept, LONG);

        // A later mutation of the shared Tiny value copies before writing,
        // leaving the other handles untouched.
        tiny.push('!');
        assert_eq!(tiny, alloc::format!("{LONG}!"));
        assert_eq!(source, LONG);
        assert_eq!(kept, LONG);
    }

    /// A unique heap view shorter than its owner still has to write the new
    /// length into the now-unshared header.
    #[test]
    fn converting_unique_truncated_heap_to_tiny_updates_the_header_length() {
        let mut source = HipStr::from(LONG);
        let prefix = 30;
        assert!(prefix > HipStr::inline_capacity());
        assert!(prefix < LONG.len());
        source.truncate(prefix);
        let tiny: TinyStr = source.convert();
        assert_eq!(tiny, &LONG[..prefix]);
        assert_eq!(tiny.len(), prefix);
    }
}

/// `reserve_exact` with the room already there answers on the inlined path.
#[test]
fn reserve_exact_that_fits() {
    let mut s = HipStr::from("x");
    s.reserve_exact(64);
    let ptr = s.as_ptr();
    s.reserve_exact(8);
    s.try_reserve_exact(8).unwrap();
    assert_eq!(s.as_ptr(), ptr, "kept in place");
}

/// `from_encoded_unchecked` keeps the representation: borrowed stays
/// borrowed, a shared buffer stays shared, inline stays inline.
#[cfg(all(
    feature = "std",
    feature = "osstr",
    feature = "path",
    feature = "bytes"
))]
#[test]
fn from_encoded_unchecked_adopts_as_is() {
    use std::ffi::OsStr;
    use std::path::Path;

    let borrowed = HipBytes::from_static(b"static name");
    // SAFETY: UTF-8
    let os = unsafe { HipOsStr::from_encoded_unchecked(borrowed.clone()) };
    assert!(os.is_borrowed());
    assert_eq!(os.as_encoded_bytes().as_ptr(), borrowed.as_ptr());
    assert_eq!(os, OsStr::new("static name"));

    let heap = HipBytes::from(&[b'x'; 64][..]);
    // SAFETY: UTF-8
    let path: HipPath = unsafe { HipOsStr::from_encoded_unchecked(heap.clone()) }.into();
    assert_eq!(
        path.as_os_str().as_encoded_bytes().as_ptr(),
        heap.as_ptr(),
        "shared"
    );
    assert_eq!(path, Path::new(core::str::from_utf8(&[b'x'; 64]).unwrap()));

    // SAFETY: UTF-8
    let inline = unsafe { HipOsStr::from_encoded_unchecked(HipBytes::from(&b"ab"[..])) };
    assert!(inline.is_inline());
    assert_eq!(inline, OsStr::new("ab"));
}
