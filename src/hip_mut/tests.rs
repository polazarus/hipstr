#![allow(
    clippy::many_single_char_names,
    reason = "test idioms: one letter per value under test"
)]

use alloc::string::String;
use alloc::vec::Vec;
use std::panic::{AssertUnwindSafe, catch_unwind};

use super::*;
use crate::enc::{Bytes, Str};
use crate::repr::{HeapKind, Kind};

const LONG: &str = "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJ";

type S<R> = Hip<Str, R>;

/// A named starting state, and the other handle that must stay untouched.
type State<R> = (&'static str, S<R>, Option<S<R>>);

fn kind<'a, E: Encoding, R: crate::repr::ReprOps<'a>>(h: &Hip<E, R>) -> Kind {
    h.repr().kind()
}

/// The starting states of a value.
fn states<R: crate::repr::ReprOps<'static>>() -> Vec<State<R>> {
    let mut states = Vec::new();
    states.push(("inline", S::<R>::from("abc"), None));
    // SAFETY: valid UTF-8
    let borrowed = unsafe { S::<R>::from_repr(R::from_borrowed(LONG.as_bytes())) };
    states.push(("borrowed", borrowed, None));
    states.push(("unique thin", S::<R>::from(LONG), None));
    let shared = S::<R>::from(LONG);
    states.push(("shared", shared.clone(), Some(shared)));
    let mut adopted = String::with_capacity(LONG.len() + 100);
    adopted.push_str(LONG);
    states.push(("adopted", S::<R>::from(adopted), None));
    states
}

/// Edits the value through the guard and through a `String` model.
fn edit<R: crate::repr::ReprOps<'static>>(m: &mut HipMut<'_, 'static, Str, R>, model: &mut String) {
    m.push_str("+tail");
    model.push_str("+tail");
    m.push('é');
    model.push('é');
    m.extend(['x', 'y']);
    model.extend(['x', 'y']);
    assert_eq!(m.pop(), model.pop());
    m.truncate(model.len() - 1);
    model.truncate(model.len() - 1);
    m.extend(["12", "345"]);
    model.extend(["12", "345"]);
    core::fmt::Write::write_fmt(m, format_args!("{}", 6)).unwrap();
    model.push('6');
    m.as_mut_str().make_ascii_uppercase();
    model.make_ascii_uppercase();
    assert_eq!(m.as_str(), model.as_str());
    assert_eq!(&**m, model.as_str());
}

fn edits_like_a_string<R: crate::repr::ReprOps<'static>>() {
    for (name, mut s, other) in states::<R>() {
        let before = String::from(s.as_inner());
        let mut model = before.clone();
        {
            let mut m = s.mutate();
            assert_eq!(m.as_str(), before, "{name}");
            assert!(m.capacity() >= m.len());
            edit(&mut m, &mut model);
        }
        assert_eq!(s.as_inner(), model, "{name}");
        if let Some(other) = other {
            assert_eq!(other.as_inner(), before, "{name}: other handle untouched");
        }
        let expected = if model.len() <= R::INLINE_CAPACITY {
            Kind::Inline
        } else if name == "adopted" && R::ADOPTS_VEC {
            // room left in the adopted buffer: no reallocation
            Kind::Heap(HeapKind::Vec)
        } else {
            Kind::Heap(HeapKind::Thin)
        };
        assert_eq!(kind(&s), expected, "{name}");
    }
}

fn noop_keeps_the_buffer<R: crate::repr::ReprOps<'static>>() {
    let mut s = S::<R>::from(LONG);
    let p = s.as_ptr();
    {
        let m = s.mutate();
        assert_eq!(m.as_str(), LONG);
    }
    assert_eq!(kind(&s), Kind::Heap(HeapKind::Thin), "no std round trip");
    assert_eq!(s.as_ptr(), p, "no copy");
    assert_eq!(s, LONG);
}

fn truncate_keeps_capacity_until_drop<R: crate::repr::ReprOps<'static>>() {
    let mut s = S::<R>::from(LONG);
    {
        let mut m = s.mutate();
        let cap = m.capacity();
        let p = m.as_str().as_ptr();
        m.truncate(2);
        assert_eq!(m.capacity(), cap, "kept while the guard lives");
        m.push_str(&LONG[2..]);
        assert_eq!(m.as_str().as_ptr(), p, "no reallocation");
        assert_eq!(m.as_str(), LONG);
        m.clear();
        assert_eq!(m.capacity(), cap);
        m.push_str("ab");
    }
    assert_eq!(s, "ab");
    assert_eq!(kind(&s), Kind::Inline, "normalized on drop");
}

fn grows_from_inline_to_thin<R: crate::repr::ReprOps<'static>>() {
    let mut s = S::<R>::default();
    {
        let mut m = s.mutate();
        for c in LONG.chars() {
            m.push(c);
        }
        m.reserve_exact(10);
        assert!(m.capacity() >= LONG.len() + 10);
        m.reserve(1000);
        assert!(m.capacity() >= LONG.len() + 1000);
    }
    assert_eq!(s, LONG);
    assert_eq!(kind(&s), Kind::Heap(HeapKind::Thin));
}

fn adopted_vector_moves_to_thin_on_growth<R: crate::repr::ReprOps<'static>>() {
    let mut s = S::<R>::from(String::from(LONG));
    {
        let mut m = s.mutate();
        let cap = m.capacity();
        m.push_str(&"x".repeat(cap - m.len() + 1));
    }
    assert_eq!(kind(&s), Kind::Heap(HeapKind::Thin));
    assert!(s.starts_with(LONG));
}

fn leaked_guard_leaves_an_empty_value<R: crate::repr::ReprOps<'static>>() {
    for (name, mut s, other) in states::<R>() {
        {
            let mut m = s.mutate();
            m.push_str("é");
            core::mem::forget(m);
        }
        assert!(s.is_empty(), "{name}");
        assert_eq!(s.as_inner(), "", "{name}");
        s.push_str("ok");
        let c = s.clone();
        assert_eq!(c, "ok", "{name}");
        assert_eq!(String::from(s.clone()), "ok", "{name}");
        drop(c);
        {
            s.mutate().push_str(LONG);
        }
        assert_eq!(s.as_inner(), alloc::format!("ok{LONG}"), "{name}");
        if let Some(other) = other {
            assert_eq!(other, LONG, "{name}");
        }
    }
}

fn panic_inside_keeps_a_valid_value<R: crate::repr::ReprOps<'static>>() {
    for (name, mut s, _other) in states::<R>() {
        let before = String::from(s.as_inner());
        let result = catch_unwind(AssertUnwindSafe(|| {
            let mut m = s.mutate();
            m.push_str("é");
            m.extend(LONG.chars().chain(core::iter::from_fn(|| panic!("boom"))));
        }));
        assert!(result.is_err(), "{name}");
        // the bytes pushed before the panic are kept (like `String`)
        assert_eq!(s.as_inner(), alloc::format!("{before}é{LONG}"), "{name}");
    }
}

fn reserve_errors_keep_the_value<R: crate::repr::ReprOps<'static>>() {
    for (name, mut s, _other) in states::<R>() {
        let before = String::from(s.as_inner());
        {
            let mut m = s.mutate();
            assert!(m.try_reserve(usize::MAX).is_err(), "{name}");
            assert!(m.try_reserve_exact(usize::MAX - 1).is_err(), "{name}");
            assert_eq!(m.as_str(), before, "{name}");
            assert!(m.try_reserve(10).is_ok(), "{name}");
            assert!(m.try_reserve_exact(10).is_ok(), "{name}");
            assert!(m.capacity() >= before.len() + 10, "{name}");
            m.push('!');
        }
        assert_eq!(s.as_inner(), alloc::format!("{before}!"), "{name}");
    }
}

#[cfg(not(all(miri, windows)))]
fn allocation_failure_keeps_the_value<R: crate::repr::ReprOps<'static>>() {
    use crate::tests::failing_alloc::failing;
    let mut s = S::<R>::from(LONG);
    {
        let mut m = s.mutate();
        let (r, consumed) = failing(|| m.try_reserve(10_000));
        assert!(r.is_err() && consumed);
        assert_eq!(m.as_str(), LONG);
        m.push_str("!");
    }
    assert_eq!(s.as_inner(), alloc::format!("{LONG}!"));
}

fn bytes_like_a_vec<R: crate::repr::ReprOps<'static>>() {
    let mut b = Hip::<Bytes, R>::from(LONG.as_bytes());
    let mut model = LONG.as_bytes().to_vec();
    {
        let mut m = b.mutate();
        m.push(0xff);
        model.push(0xff);
        m.extend_from_slice(b"xyz");
        model.extend_from_slice(b"xyz");
        m.extend([1u8, 2]);
        model.extend([1u8, 2]);
        m.extend(&[3u8]);
        model.extend(&[3u8]);
        assert_eq!(m.pop(), model.pop());
        m[0] = b'!';
        model[0] = b'!';
        m.as_mut()[1] = b'?';
        model[1] = b'?';
        m.reserve(4);
        let spare = m.spare_capacity_mut();
        assert!(spare.len() >= 4);
        for (slot, byte) in spare[..4].iter_mut().zip(0u8..) {
            slot.write(byte);
        }
        // SAFETY: 4 more bytes written
        unsafe { m.set_len(m.len() + 4) };
        model.extend([0, 1, 2, 3]);
        assert_eq!(m.as_slice(), model.as_slice());
        assert!(!m.as_mut_ptr().is_null());
        m.truncate(model.len() - 2);
        model.truncate(model.len() - 2);
        assert_eq!(m.as_mut_slice(), model.as_slice());
        assert!(!m.is_empty());
        m.clear();
        assert!(m.is_empty());
        assert_eq!(m.pop(), None);
        m.extend_from_slice(&model);
    }
    assert_eq!(b.as_inner(), model.as_slice());
}

/// Every `Vec<u8>` operation of the guard, against `Vec`.
fn byte_ops_like_a_vec<R: crate::repr::ReprOps<'static>>() {
    let starts: [&[u8]; 3] = [b"ab", LONG.as_bytes(), b""];
    for start in starts {
        let shared = Hip::<Bytes, R>::from(start);
        let mut b = shared.clone();
        let mut v = start.to_vec();
        {
            let mut m = b.mutate();
            m.insert(0, b'x');
            v.insert(0, b'x');
            *m.insert_mut(1, b'y') += 1;
            *v.insert_mut(1, b'y') += 1;
            *m.push_mut(b'z') += 1;
            v.push(b'z' + 1);
            m.push_slice(b"AbcAbc");
            v.extend_from_slice(b"AbcAbc");
            assert_eq!(m.remove(1), v.remove(1));
            assert_eq!(m.swap_remove(0), v.swap_remove(0));
            assert_eq!(m.pop_if(|b| *b == b'c'), v.pop_if(|b| *b == b'c'));
            assert_eq!(m.pop_if(|b| *b == b'?'), v.pop_if(|b| *b == b'?'));
            m.extend_from_slice(b"aabbbcca");
            v.extend_from_slice(b"aabbbcca");
            m.dedup();
            v.dedup();
            m.dedup_by_key(|b| b.to_ascii_lowercase());
            v.dedup_by_key(|b| b.to_ascii_lowercase());
            m.dedup_by(|a, b| a.abs_diff(*b) == 1);
            v.dedup_by(|a, b| a.abs_diff(*b) == 1);
            m.retain(|b| *b != b'a');
            v.retain(|b| *b != b'a');
            m.retain_mut(|b| {
                *b = b.wrapping_add(1);
                *b != b'c'
            });
            v.retain_mut(|b| {
                *b = b.wrapping_add(1);
                *b != b'c'
            });
            m.resize(v.len() + 3, b'-');
            v.resize(v.len() + 3, b'-');
            let mut i = 0;
            m.resize_with(v.len() + 2, || {
                i += 1;
                i
            });
            let mut i = 0;
            v.resize_with(v.len() + 2, || {
                i += 1;
                i
            });
            m.extend_from_within(1..3);
            v.extend_from_within(1..3);
            m.make_ascii_uppercase();
            v.make_ascii_uppercase();
            m.make_ascii_lowercase();
            v.make_ascii_lowercase();
            let cap = m.capacity();
            let tail = m.split_off(2);
            let vtail = v.split_off(2);
            assert_eq!(tail.as_inner(), vtail.as_slice());
            assert_eq!(m.capacity(), cap, "kept by `split_off`");
            m.resize(1, 0);
            v.resize(1, 0);
            assert_eq!(m.as_slice(), v.as_slice());
            m.shrink_to_fit();
            m.shrink_to(10);
            assert_eq!(m.as_slice(), v.as_slice());
        }
        assert_eq!(b.as_inner(), v.as_slice());
        assert_eq!(shared.as_inner(), start, "the other handle is untouched");
    }
}

/// Every `String` operation of the guard, against `String`.
fn str_ops_like_a_string<R: crate::repr::ReprOps<'static>>() {
    for start in ["ab", LONG, ""] {
        let shared = S::<R>::from(start);
        let mut s = shared.clone();
        let mut model = String::from(start);
        {
            let mut m = s.mutate();
            m.insert(0, 'é');
            model.insert(0, 'é');
            m.insert_str(2, "xyz");
            model.insert_str(2, "xyz");
            assert_eq!(m.remove(2), model.remove(2));
            m.replace_range(..2, "ÀB");
            model.replace_range(..2, "ÀB");
            m.retain(|c| c != 'y');
            model.retain(|c| c != 'y');
            m.extend_from_within(..3);
            model.extend_from_within(..3);
            m.extend([&'1', &'2']);
            model.extend([&'1', &'2']);
            m.extend([String::from("3"), String::from("4")]);
            model.push_str("34");
            m.extend([alloc::boxed::Box::<str>::from("5")]);
            model.push('5');
            m.extend([alloc::borrow::Cow::Borrowed("6")]);
            model.push('6');
            m += "7";
            model += "7";
            m.make_ascii_uppercase();
            model.make_ascii_uppercase();
            m.make_ascii_lowercase();
            model.make_ascii_lowercase();
            let tail = m.split_off(3);
            assert_eq!(tail.as_inner(), model.split_off(3));
            assert_eq!(m.as_str(), model);
        }
        assert_eq!(s.as_inner(), model);
        assert_eq!(shared.as_inner(), start, "the other handle is untouched");
    }
}

/// `drain`, `splice` and `extract_if` through the guard, against `Vec`, from
/// every starting state, fully and partly consumed.
#[expect(clippy::many_single_char_names, reason = "mirrors the std model")]
fn byte_iterators_like_a_vec<R: crate::repr::ReprOps<'static>>() {
    let starts: [&[u8]; 3] = [b"a1b2", LONG.as_bytes(), b""];
    for start in starts {
        let shared = Hip::<Bytes, R>::from(start);
        let mut b = shared.clone();
        let mut v = start.to_vec();
        {
            let mut m = b.mutate();
            let n = v.len();
            let r = n / 4..n / 2;
            let got: Vec<u8> = m.drain(r.clone()).rev().collect();
            let want: Vec<u8> = v.drain(r).rev().collect();
            assert_eq!(got, want);
            // partly consumed: the whole range goes anyway
            let mut d = m.drain(..1.min(m.len()));
            let mut vd = v.drain(..1.min(v.len()));
            assert_eq!(d.as_slice(), vd.as_slice());
            assert_eq!(d.len(), vd.len());
            assert_eq!(d.next(), vd.next());
            drop((d, vd));
            assert_eq!(m.as_slice(), v.as_slice());

            let long = [b'#'; 100];
            let got: Vec<u8> = m.splice(..0, long).collect();
            let want: Vec<u8> = v.splice(..0, long).collect();
            assert_eq!(got, want);
            let n = v.len();
            let got: Vec<u8> = m.splice(n - 3.., *b"XY").collect();
            let want: Vec<u8> = v.splice(n - 3.., *b"XY").collect();
            assert_eq!(got, want);
            // unconsumed splice: the replacement is still inserted
            drop(m.splice(1..4, *b"!"));
            drop(v.splice(1..4, *b"!"));
            assert_eq!(m.as_slice(), v.as_slice());

            m.extend_from_slice(b"a1b2c3d4");
            v.extend_from_slice(b"a1b2c3d4");
            let n = v.len();
            let got: Vec<u8> = m.extract_if(n - 8.., |b| b.is_ascii_digit()).collect();
            let want: Vec<u8> = v.extract_if(n - 8.., |b| b.is_ascii_digit()).collect();
            assert_eq!(got, want);
            // partly consumed: unvisited bytes are kept
            let mut e = m.extract_if(.., |b| *b == b'#');
            let mut ve = v.extract_if(.., |b| *b == b'#');
            assert_eq!(e.next(), ve.next());
            assert_eq!(e.next(), ve.next());
            drop((e, ve));
            // the filter may change kept bytes
            let got: Vec<u8> = m
                .extract_if(.., |b| {
                    *b = b.to_ascii_uppercase();
                    *b == b'#'
                })
                .collect();
            let want: Vec<u8> = v
                .extract_if(.., |b| {
                    *b = b.to_ascii_uppercase();
                    *b == b'#'
                })
                .collect();
            assert_eq!(got, want);
            assert_eq!(m.as_slice(), v.as_slice());
        }
        assert_eq!(b.as_inner(), v.as_slice());
        assert_eq!(shared.as_inner(), start, "the other handle is untouched");
    }
}

/// A panicking `extract_if` filter keeps a valid value with every byte not
/// yet extracted.
fn extract_if_panic_keeps_the_rest<R: crate::repr::ReprOps<'static>>() {
    for start in [&b"abcdef"[..], LONG.as_bytes()] {
        let mut b = Hip::<Bytes, R>::from(start);
        let r = catch_unwind(AssertUnwindSafe(|| {
            let mut m = b.mutate();
            let mut seen = 0;
            m.extract_if(.., |b| {
                seen += 1;
                assert!(seen < 4, "boom");
                *b == b'b'
            })
            .for_each(drop);
        }));
        assert!(r.is_err());
        let mut want = start.to_vec();
        want.remove(1);
        assert_eq!(b.as_inner(), want.as_slice());
    }
}

/// `drain` through the guard of a string, against `String`.
fn str_drain_like_a_string<R: crate::repr::ReprOps<'static>>() {
    for (name, mut s, other) in states::<R>() {
        let mut model = String::from(s.as_inner());
        model.push_str("αβγ");
        {
            let mut m = s.mutate();
            m.push_str("αβγ");
            let n = model.len();
            let got: String = m.drain(n - 6..n - 2).collect();
            let want: String = model.drain(n - 6..n - 2).collect();
            assert_eq!(got, want, "{name}");
            let mut d = m.drain(1..);
            let mut md = model.drain(1..);
            assert_eq!(d.as_str(), md.as_str(), "{name}");
            assert_eq!(d.next_back(), md.next_back(), "{name}");
            drop((d, md));
            assert_eq!(m.as_str(), model, "{name}");
        }
        assert_eq!(s.as_inner(), model, "{name}");
        if let Some(other) = other {
            assert_eq!(other.as_inner(), LONG, "{name}: other handle");
        }
    }
}

#[test]
#[should_panic = "start index 1 is not a char boundary"]
fn str_drain_inside_a_char() {
    let mut s = crate::HipStr::from("é");
    drop(s.mutate().drain(1..));
}

/// `append` empties any byte vector into the guard: a `Vec`, a value of
/// another size, encoding or backend (shared: the other handle keeps its
/// bytes), and another guard.
fn append_any_byte_vector<R: crate::repr::ReprOps<'static>>() {
    for start in [&b"ab"[..], LONG.as_bytes(), b""] {
        let mut b = Hip::<Bytes, R>::from(start);
        let mut want = start.to_vec();
        let mut v = b"vec".to_vec();
        let mut small = crate::SmallBytes::from(LONG.as_bytes());
        let kept = small.clone();
        #[cfg(feature = "bstr")]
        let mut bstr = crate::HipBStr::from(&b"bstr"[..]);
        let mut other = Hip::<Bytes, R>::from(&b"guard"[..]);
        {
            let mut m = b.mutate();
            m.append(&mut v);
            want.extend_from_slice(b"vec");
            m.append(&mut small);
            want.extend_from_slice(LONG.as_bytes());
            #[cfg(feature = "bstr")]
            {
                m.append(&mut bstr);
                want.extend_from_slice(b"bstr");
            }
            m.append(&mut other.mutate());
            want.extend_from_slice(b"guard");
            m.append(&mut Vec::new());
            assert_eq!(m.as_slice(), want.as_slice());
        }
        assert_eq!(b.as_inner(), want.as_slice());
        assert!(v.is_empty() && small.is_empty() && other.is_empty());
        #[cfg(feature = "bstr")]
        assert!(bstr.is_empty());
        assert_eq!(
            kept.as_inner(),
            LONG.as_bytes(),
            "the other handle is untouched"
        );
    }
}

/// Appending to an empty value moves the source's buffer over when the
/// representation can hold it, for the value and for the guard.
fn append_moves_the_buffer<R: crate::repr::ReprOps<'static>>() {
    type B<R> = Hip<Bytes, R>;
    let long = LONG.as_bytes();

    // a unique value of the same type moves
    let mut src = B::<R>::from(long);
    let ptr = src.as_ptr();
    let mut b = B::<R>::default();
    b.append(&mut src);
    assert_eq!((b.as_inner(), b.as_ptr()), (long, ptr));
    assert!(src.is_empty());
    let mut src = B::<R>::from(long);
    let ptr = src.as_ptr();
    let mut b = B::<R>::default();
    b.mutate().append(&mut src);
    assert_eq!((b.as_inner(), b.as_ptr()), (long, ptr));

    // a unique value of another representation and backend moves
    let mut src = crate::LocalHipBytes::from(long);
    let ptr = src.as_ptr();
    let mut b = B::<R>::default();
    b.append(&mut src);
    assert_eq!((b.as_inner(), b.as_ptr()), (long, ptr));
    assert!(src.is_empty());

    // a vector is adopted when the representation adopts vectors
    let mut v = long.to_vec();
    let ptr = v.as_ptr();
    let mut b = B::<R>::default();
    b.mutate().append(&mut v);
    assert_eq!(b.as_inner(), long);
    assert_eq!(b.as_ptr() == ptr, R::ADOPTS_VEC);
    assert_eq!(v, b"");

    // a shared value: the value shares it, the guard copies it
    let mut src = B::<R>::from(long);
    let kept = src.clone();
    let ptr = src.as_ptr();
    let mut b = B::<R>::default();
    b.append(&mut src);
    assert_eq!((b.as_inner(), b.as_ptr()), (long, ptr));
    let mut src = kept.clone();
    let mut b = B::<R>::default();
    b.mutate().append(&mut src);
    assert_eq!(b.as_inner(), long);
    assert_ne!(b.as_ptr(), kept.as_ptr());
    assert_eq!(kept.as_inner(), long);
    assert!(src.is_empty());

    // a borrowed value is copied into an owned one
    let local = long.to_vec();
    let mut src = crate::HipBytes::borrowed(&local[..]);
    let mut b = B::<R>::default();
    b.append(&mut src);
    assert_eq!(b.as_inner(), long);
    assert_ne!(b.as_ptr(), local.as_ptr());
    assert!(src.is_empty());
    drop(src);
    drop(local);
    assert_eq!(b.as_inner(), long);

    // a source guard moves too
    let mut other = B::<R>::from(long);
    let ptr = other.as_ptr();
    let mut b = B::<R>::default();
    b.append(&mut other.mutate());
    assert_eq!((b.as_inner(), b.as_ptr()), (long, ptr));
    assert!(other.is_empty());
}

macro_rules! suite {
    ($name:ident, $r:ty) => {
        mod $name {

            #[test]
            fn edits_like_a_string() {
                super::edits_like_a_string::<$r>();
            }

            #[test]
            fn noop_keeps_the_buffer() {
                super::noop_keeps_the_buffer::<$r>();
            }

            #[test]
            fn truncate_keeps_capacity_until_drop() {
                super::truncate_keeps_capacity_until_drop::<$r>();
            }

            #[test]
            fn grows_from_inline_to_thin() {
                super::grows_from_inline_to_thin::<$r>();
            }

            #[test]
            fn adopted_vector_moves_to_thin_on_growth() {
                super::adopted_vector_moves_to_thin_on_growth::<$r>();
            }

            #[test]
            fn leaked_guard_leaves_an_empty_value() {
                super::leaked_guard_leaves_an_empty_value::<$r>();
            }

            #[test]
            fn panic_inside_keeps_a_valid_value() {
                super::panic_inside_keeps_a_valid_value::<$r>();
            }

            #[test]
            fn reserve_errors_keep_the_value() {
                super::reserve_errors_keep_the_value::<$r>();
            }

            #[cfg(not(all(miri, windows)))]
            #[test]
            fn allocation_failure_keeps_the_value() {
                super::allocation_failure_keeps_the_value::<$r>();
            }

            #[test]
            fn bytes_like_a_vec() {
                super::bytes_like_a_vec::<$r>();
            }

            #[test]
            fn byte_ops_like_a_vec() {
                super::byte_ops_like_a_vec::<$r>();
            }

            #[test]
            fn str_ops_like_a_string() {
                super::str_ops_like_a_string::<$r>();
            }

            #[test]
            fn byte_iterators_like_a_vec() {
                super::byte_iterators_like_a_vec::<$r>();
            }

            #[test]
            fn extract_if_panic_keeps_the_rest() {
                super::extract_if_panic_keeps_the_rest::<$r>();
            }

            #[test]
            fn str_drain_like_a_string() {
                super::str_drain_like_a_string::<$r>();
            }

            #[test]
            fn append_any_byte_vector() {
                super::append_any_byte_vector::<$r>();
            }

            #[test]
            fn append_moves_the_buffer() {
                super::append_moves_the_buffer::<$r>();
            }
        }
    };
}

#[cfg(feature = "hip")]
suite!(wide_rc, crate::repr::Wide<'static, crate::Rc>);
#[cfg(feature = "hip")]
suite!(wide_arc, crate::repr::Wide<'static, crate::Arc>);
#[cfg(feature = "hip")]
suite!(wide_unique, crate::repr::Wide<'static, crate::Unique>);
#[cfg(feature = "small")]
suite!(small_rc, crate::repr::Small<'static, crate::Rc>);
#[cfg(feature = "small")]
suite!(small_arc, crate::repr::Small<'static, crate::Arc>);
#[cfg(feature = "small")]
suite!(small_unique, crate::repr::Small<'static, crate::Unique>);
#[cfg(feature = "tiny")]
suite!(tiny_rc, crate::repr::Tiny<crate::Rc>);
#[cfg(feature = "tiny")]
suite!(tiny_arc, crate::repr::Tiny<crate::Arc>);
#[cfg(feature = "tiny")]
suite!(tiny_unique, crate::repr::Tiny<crate::Unique>);

/// A unique `Wide` slice past the start of its buffer is edited where it is,
/// and moves to the front of the buffer when only the room before it is left.
#[cfg(feature = "hip")]
#[test]
fn wide_view_at_an_offset() {
    let expected = alloc::format!("{}{LONG}!", &LONG[10..]);

    // room after the view: edited in place
    let mut buffer = String::with_capacity(2 * LONG.len() + 10);
    buffer.push_str(LONG);
    buffer.push_str(LONG);
    let whole = crate::HipStr::from(buffer);
    let mut s = whole.slice(10..);
    let p = s.as_ptr();
    drop(whole);
    {
        let mut m = s.mutate();
        assert_eq!(m.as_str().as_ptr(), p, "no copy on entry");
        m.push('!');
        assert_eq!(m.as_str().as_ptr(), p, "room after the view");
    }
    assert_eq!(s, expected);

    // no room after the view: moved to the front, without reallocating
    let mut buffer = String::with_capacity(2 * LONG.len());
    buffer.push_str(LONG);
    buffer.push_str(LONG);
    let whole = crate::HipStr::from(buffer);
    let start = whole.as_ptr();
    let mut s = whole.slice(10..);
    drop(whole);
    {
        let mut m = s.mutate();
        assert_eq!(m.capacity(), m.len(), "the view ends the buffer");
        m.push('!');
        assert_eq!(m.as_str().as_ptr(), start, "moved to the front");
    }
    assert_eq!(s, expected);
}

/// A `Small` heap value showing part of its buffer drops the tail.
#[cfg(feature = "small")]
#[test]
fn small_partial_view() {
    let mut s = crate::SmallStr::from(alloc::format!("{LONG}{LONG}"));
    s.truncate(LONG.len());
    assert!(s.is_allocated());
    {
        let mut m = s.mutate();
        assert_eq!(m.as_str(), LONG);
        m.push_str("!");
    }
    assert_eq!(s, alloc::format!("{LONG}!"));
}

#[cfg(feature = "osstr")]
#[test]
fn os_string_push() {
    use std::ffi::OsStr;
    let mut s = crate::HipOsStr::borrowed("abc");
    {
        let mut m = s.mutate();
        m.push("def");
        m.push(LONG);
        assert_eq!(m.as_os_str(), OsStr::new(&alloc::format!("abcdef{LONG}")));
        assert_eq!(m.as_ref(), OsStr::new(&alloc::format!("abcdef{LONG}")));
    }
    assert_eq!(s, OsStr::new(&alloc::format!("abcdef{LONG}")));
    assert_eq!(kind(&s), Kind::Heap(HeapKind::Thin));
}

#[cfg(feature = "osstr")]
#[test]
fn os_string_ops() {
    use core::fmt::Write;
    use std::ffi::{OsStr, OsString};
    let mut s = crate::HipOsStr::borrowed("aB");
    let mut model = OsString::from("aB");
    {
        let mut m = s.mutate();
        m.extend([OsStr::new("c")]);
        m.extend([OsString::from("d")]);
        m.extend([alloc::borrow::Cow::Borrowed(OsStr::new("e"))]);
        write!(m, "{}", 1).unwrap();
        model.push("cde1");
        m.make_ascii_uppercase();
        model.make_ascii_uppercase();
        m.make_ascii_lowercase();
        model.make_ascii_lowercase();
        assert_eq!(m.as_os_str(), model);
    }
    assert_eq!(s, model);
}

#[cfg(feature = "path")]
#[test]
fn path_ops() {
    use std::path::{Path, PathBuf};
    let mut s = crate::HipPath::borrowed("dir/file.tar");
    let mut model = PathBuf::from("dir/file.tar");
    {
        let mut m = s.mutate();
        assert_eq!(m.set_extension("gz"), model.set_extension("gz"));
        assert_eq!(m.add_extension("bz2"), model.add_extension("bz2"));
        m.set_file_name("other");
        model.set_file_name("other");
        m.extend(["a", "b"]);
        model.extend(["a", "b"]);
        assert_eq!(m.pop(), model.pop());
        m.push("/abs");
        #[expect(
            clippy::path_buf_push_overwrite,
            reason = "the overwrite is under test"
        )]
        model.push("/abs");
        assert_eq!(m.as_path(), model);
        assert!(m.pop());
        assert!(!m.pop());
        assert!(!m.set_extension("x"), "no file name");
        assert!(!m.add_extension("x"), "no file name");
        model = PathBuf::from("/");
        assert_eq!(m.as_path(), model);
    }
    assert_eq!(s, Path::new("/"));
}

#[cfg(feature = "path")]
#[test]
#[should_panic(expected = "extension cannot contain path separators")]
fn path_extension_with_a_separator() {
    let mut s = crate::HipPath::from("a");
    s.mutate().set_extension("b/c");
}

#[cfg(feature = "bstr")]
#[test]
fn bstr_write_and_ascii() {
    use core::fmt::Write;
    let lower = LONG.to_ascii_lowercase();
    let shared = crate::HipBStr::from(lower.as_str());
    let mut s = shared.clone();
    // nothing to lowercase: a shared value stays shared
    s.make_ascii_lowercase();
    assert_eq!(s.as_ptr(), shared.as_ptr());
    {
        let mut m = s.mutate();
        write!(m, "{}", 42).unwrap();
        m.make_ascii_uppercase();
    }
    assert_eq!(
        s,
        alloc::format!("{}42", LONG.to_ascii_uppercase()).as_bytes()
    );
}

#[cfg(feature = "path")]
#[test]
fn path_push() {
    use std::path::Path;
    let mut s = crate::HipPath::borrowed("abc");
    {
        let mut m = s.mutate();
        m.push("def");
        assert_eq!(m.as_path(), Path::new("abc/def"));
    }
    assert_eq!(s, Path::new("abc/def"));
}

#[cfg(feature = "str")]
#[test]
fn display_and_debug() {
    let mut s = crate::HipStr::from("a\"b");
    let m = s.mutate();
    assert_eq!(alloc::format!("{m}"), "a\"b");
    assert_eq!(alloc::format!("{m:?}"), "\"a\\\"b\"");
}

#[cfg(feature = "str")]
#[test]
#[should_panic(expected = "new length is not on a char boundary")]
fn truncate_inside_a_char() {
    let mut s = crate::HipStr::from("é");
    s.mutate().truncate(1);
}

#[test]
fn send_and_sync() {
    fn check<T: Send + Sync>() {}
    #[cfg(feature = "hip")]
    check::<HipMut<'static, 'static, Str, crate::repr::Wide<'static, crate::Arc>>>();
    #[cfg(feature = "tiny")]
    check::<HipMut<'static, 'static, Bytes, crate::repr::Tiny<crate::Arc>>>();
}

/// A panic inside `with_hip` (the guard is synced, its length written back)
/// leaves the value as the closure left it.
#[cfg(feature = "str")]
#[test]
fn panic_while_synced_keeps_the_value() {
    let mut s = crate::HipStr::from(LONG);
    let r = catch_unwind(AssertUnwindSafe(|| {
        let mut m = s.mutate();
        m.push_str("x");
        m.with_hip(|h| {
            h.push_str("y");
            panic!("inside");
        });
    }));
    assert!(r.is_err());
    assert_eq!(s, alloc::format!("{LONG}xy"));
}

/// A caught panic inside `with_hip` must not leave the live guard corrupted:
/// its cached length is restored during unwinding and it remains usable.
#[cfg(feature = "str")]
#[test]
fn panic_while_synced_guard_is_restored() {
    let mut s = crate::HipStr::from(LONG);
    let mut m = s.mutate();
    let r = catch_unwind(AssertUnwindSafe(|| {
        m.with_hip(|h| {
            h.push_str("!");
            panic!("inside");
        });
    }));
    assert!(r.is_err());
    assert_eq!(m.len(), LONG.len() + 1);
    assert_eq!(m.as_str(), alloc::format!("{LONG}!"));
    m.push_str("?");
    drop(m);
    assert_eq!(s, alloc::format!("{LONG}!?"));
}

/// The string guard as `&mut str`: `DerefMut`, `AsMut` and `fmt::Write`.
#[cfg(feature = "str")]
#[test]
fn str_guard_as_mut_str() {
    use core::fmt::Write;
    let mut s = crate::HipStr::from("abc");
    {
        let mut m = s.mutate();
        let r: &mut str = &mut m;
        r.make_ascii_uppercase();
        AsMut::<str>::as_mut(&mut m).make_ascii_lowercase();
        m.write_char('é').unwrap();
        write!(m, "{}", 1).unwrap();
    }
    assert_eq!(s, "abcé1");
}

/// The `BStr` guard as `&mut BStr`.
#[cfg(feature = "bstr")]
#[test]
fn bstr_guard_as_mut_bstr() {
    let mut s = crate::HipBStr::from("abc");
    {
        let mut m = s.mutate();
        let r: &mut ::bstr::BStr = &mut m;
        r[0] = b'x';
    }
    assert_eq!(s, b"xbc");
}

/// The byte drains as `AsRef<[u8]>`, like `vec::Drain`.
#[cfg(feature = "bytes")]
#[test]
fn byte_drain_as_ref() {
    let mut b = crate::HipBytes::from(b"abcdef".as_slice());
    {
        let mut d = b.drain(1..4);
        assert_eq!(d.next(), Some(b'b'));
        assert_eq!(AsRef::<[u8]>::as_ref(&d), b"cd");
    }
    {
        let mut m = b.mutate();
        let d = m.drain(1..);
        assert_eq!(AsRef::<[u8]>::as_ref(&d), b"ef");
    }
    assert_eq!(b, b"a");
}

/// The value's own entry points to the shared operations, against `Vec` and
/// `String` (the guard's are covered by the suites).
#[cfg(all(feature = "bytes", feature = "str"))]
#[test]
fn value_ops_like_std() {
    let mut b = crate::HipBytes::from(b"abcde".as_slice());
    let mut v = b"abcde".to_vec();
    assert_eq!(b.swap_remove(1), v.swap_remove(1));
    assert_eq!(b.pop_if(|x| *x == b'z'), v.pop_if(|x| *x == b'z'));
    assert_eq!(b.pop_if(|x| *x == b'd'), v.pop_if(|x| *x == b'd'));
    b.extend_from_within(1..);
    v.extend_from_within(1..);
    // short source: copied, even into an empty value
    let mut e = crate::HipBytes::new();
    e.append(&mut b);
    v.append(&mut alloc::vec::Vec::new());
    assert_eq!(e, v);
    assert!(b.is_empty());
    assert_eq!(b.pop_if(|_| true), None);

    let mut s = crate::HipStr::from("aé");
    s.extend_from_within(1..);
    assert_eq!(s, "aéé");
    {
        let mut m = s.mutate();
        m.truncate(10); // longer: no effect
        assert_eq!(m.as_str(), "aéé");
    }
}

/// `finish` with `SYNCED` (a guard dropped after `relink` unwound, which
/// needs an allocation failure that panics): the value already holds its
/// real length, so only the normalization happens.
#[test]
fn finish_when_already_synced() {
    let mut h = crate::HipStr::from("a string long enough for the heap");
    let ptr = h.as_ptr();
    // SAFETY: a live value that holds its real length
    unsafe { finish(NonNull::from(&mut h), SYNCED) };
    assert_eq!(h, "a string long enough for the heap");
    assert_eq!(h.as_ptr(), ptr, "kept in place");
}
