//! Read and construction costs per representation (`cargo bench --bench repr`).
//!
//! Reads go over many values (distinct allocations), so that the loop is not
//! hoisted and each read pays its own pointer chase.

use divan::{Bencher, black_box};
use hipstr::{HipStr, SmallStr, TinyStr};

fn main() {
    divan::main();
}

const N: usize = 1024;
const LONG: &str = "a string long enough for the heap of every representation, 64 B";

fn heap_strings() -> Vec<String> {
    (0..N).map(|i| format!("{LONG}{i}")).collect()
}

/// Touches the length and the last byte of each value (through the slice).
#[inline]
fn read_all<'a, S: AsRef<str> + 'a>(values: impl IntoIterator<Item = &'a S>) -> usize {
    values.into_iter().fold(0, |acc, s| {
        let b = s.as_ref().as_bytes();
        acc + b.len() + usize::from(b[b.len() - 1])
    })
}

mod read {
    use super::{Bencher, HipStr, N, SmallStr, TinyStr, black_box, heap_strings, read_all};

    #[divan::bench]
    fn small_heap(bencher: Bencher) {
        let values: Vec<SmallStr> = heap_strings()
            .iter()
            .map(|s| SmallStr::from(s.as_str()))
            .collect();
        bencher.bench(|| read_all(black_box(&values)));
    }

    #[divan::bench]
    fn small_borrowed(bencher: Bencher) {
        let strings = heap_strings();
        let values: Vec<SmallStr> = strings
            .iter()
            .map(|s| SmallStr::borrowed(s.as_str()))
            .collect();
        bencher.bench(|| read_all(black_box(&values)));
    }

    #[divan::bench]
    fn small_inline(bencher: Bencher) {
        let values: Vec<SmallStr> = (0..N).map(|i| SmallStr::from(format!("s{i}"))).collect();
        bencher.bench(|| read_all(black_box(&values)));
    }

    #[divan::bench]
    fn tiny_heap(bencher: Bencher) {
        let values: Vec<TinyStr> = heap_strings()
            .iter()
            .map(|s| TinyStr::from(s.as_str()))
            .collect();
        bencher.bench(|| read_all(black_box(&values)));
    }

    #[divan::bench]
    fn tiny_inline(bencher: Bencher) {
        let values: Vec<TinyStr> = (0..N).map(|i| TinyStr::from(format!("s{i}"))).collect();
        bencher.bench(|| read_all(black_box(&values)));
    }

    /// Control: the 3-word representation is not changed.
    #[divan::bench]
    fn hip_heap(bencher: Bencher) {
        let values: Vec<HipStr> = heap_strings()
            .iter()
            .map(|s| HipStr::from(s.as_str()))
            .collect();
        bencher.bench(|| read_all(black_box(&values)));
    }
}

/// Mixed kinds in pseudo-random order, over more values than a branch
/// predictor can memorize (a short repeated pattern would be learned, which
/// favors branchy reads unrealistically).
mod read_mixed {
    use super::{Bencher, LONG, SmallStr, TinyStr, black_box, read_all};

    const M: usize = 16 * 1024;

    fn kinds() -> Vec<u64> {
        let mut x = 0x2545_F491_4F6C_DD1D_u64;
        (0..M)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x % 3
            })
            .collect()
    }

    fn long(i: usize) -> String {
        format!("{LONG}{i}")
    }

    #[divan::bench]
    fn small_inline_heap_borrowed(bencher: Bencher) {
        let strings: Vec<String> = (0..M).map(long).collect();
        let values: Vec<SmallStr> = kinds()
            .iter()
            .enumerate()
            .map(|(i, k)| match k {
                0 => SmallStr::from(format!("s{i}")),
                1 => SmallStr::from(strings[i].as_str()),
                _ => SmallStr::borrowed(strings[i].as_str()),
            })
            .collect();
        bencher.bench(|| read_all(black_box(&values)));
    }

    #[divan::bench]
    fn tiny_inline_heap(bencher: Bencher) {
        let values: Vec<TinyStr> = kinds()
            .iter()
            .enumerate()
            .map(|(i, k)| {
                if *k == 0 {
                    TinyStr::from(format!("s{i}"))
                } else {
                    TinyStr::from(long(i))
                }
            })
            .collect();
        bencher.bench(|| read_all(black_box(&values)));
    }
}

mod from_string {
    use super::{Bencher, HipStr, LONG, SmallStr, TinyStr};

    #[divan::bench]
    fn small(bencher: Bencher) {
        bencher
            .with_inputs(|| String::from(LONG))
            .bench_values(SmallStr::from);
    }

    #[divan::bench]
    fn tiny(bencher: Bencher) {
        bencher
            .with_inputs(|| String::from(LONG))
            .bench_values(TinyStr::from);
    }

    /// Control: adopts the buffer on both branches.
    #[divan::bench]
    fn hip(bencher: Bencher) {
        bencher
            .with_inputs(|| String::from(LONG))
            .bench_values(HipStr::from);
    }
}

/// Conversions that keep the buffer, against the copy they replace.
mod convert {
    use hipstr::{HipBytes, HipCStr, LocalHipStr};

    use super::{Bencher, HipStr, LONG, TinyStr};

    #[divan::bench]
    fn wide_to_tiny(bencher: Bencher) {
        bencher
            .with_inputs(|| HipStr::from(LONG))
            .bench_values(|s| -> TinyStr { s.convert() });
    }

    #[divan::bench]
    fn wide_to_tiny_copy(bencher: Bencher) {
        bencher
            .with_inputs(|| HipStr::from(LONG))
            .bench_values(|s| TinyStr::from(s.as_str()));
    }

    #[divan::bench]
    fn arc_to_rc(bencher: Bencher) {
        bencher
            .with_inputs(|| HipStr::from(LONG))
            .bench_values(|s| -> LocalHipStr { s.convert() });
    }

    #[divan::bench]
    fn arc_to_rc_copy(bencher: Bencher) {
        bencher
            .with_inputs(|| HipStr::from(LONG))
            .bench_values(|s| LocalHipStr::from(s.as_str()));
    }

    #[divan::bench]
    fn cstr_to_bytes(bencher: Bencher) {
        bencher
            .with_inputs(|| HipCStr::try_from(LONG).unwrap())
            .bench_values(|c| -> HipBytes { c.convert() });
    }

    #[divan::bench]
    fn cstr_to_bytes_copy(bencher: Bencher) {
        bencher
            .with_inputs(|| HipCStr::try_from(LONG).unwrap())
            .bench_values(|c| HipBytes::from(c.to_bytes()));
    }
}

/// Building a string piece by piece: through the value's own methods
/// (copy-on-write checks on every call), through the in-place guard
/// (`mutate`), and with `String` as the baseline.
mod push {
    use super::{Bencher, HipStr, SmallStr, TinyStr, black_box};

    const LENS: [usize; 3] = [8, 64, 4096];
    const CHUNK: &str = "0123456789";

    #[divan::bench(args = LENS)]
    fn string(bencher: Bencher, n: usize) {
        bencher.bench(|| {
            let mut s = String::new();
            for _ in 0..black_box(n) {
                s.push(black_box('a'));
            }
            s
        });
    }

    #[divan::bench(args = LENS)]
    fn string_reserved(bencher: Bencher, n: usize) {
        bencher.bench(|| {
            let mut s = String::with_capacity(n);
            for _ in 0..black_box(n) {
                s.push(black_box('a'));
            }
            s
        });
    }

    #[divan::bench(args = LENS)]
    fn string_str(bencher: Bencher, n: usize) {
        bencher.bench(|| {
            let mut s = String::new();
            for _ in 0..=(black_box(n) / CHUNK.len()) {
                s.push_str(black_box(CHUNK));
            }
            s
        });
    }

    macro_rules! per_repr {
        ($($m:ident: $t:ty;)*) => {$(
            mod $m {
                use super::*;

                #[divan::bench(args = LENS)]
                fn direct(bencher: Bencher, n: usize) {
                    bencher.bench(|| {
                        let mut s = <$t>::new();
                        for _ in 0..black_box(n) {
                            s.push(black_box('a'));
                        }
                        s
                    });
                }

                #[divan::bench(args = LENS)]
                fn guard(bencher: Bencher, n: usize) {
                    bencher.bench(|| {
                        let mut s = <$t>::new();
                        {
                            let mut m = s.mutate();
                            for _ in 0..black_box(n) {
                                m.push(black_box('a'));
                            }
                        }
                        s
                    });
                }

                #[divan::bench(args = LENS)]
                fn guard_reserved(bencher: Bencher, n: usize) {
                    bencher.bench(|| {
                        let mut s = <$t>::new();
                        {
                            let mut m = s.mutate();
                            m.reserve(n);
                            for _ in 0..black_box(n) {
                                m.push(black_box('a'));
                            }
                        }
                        s
                    });
                }

                #[divan::bench(args = LENS)]
                fn direct_str(bencher: Bencher, n: usize) {
                    bencher.bench(|| {
                        let mut s = <$t>::new();
                        for _ in 0..black_box(n) / CHUNK.len() + 1 {
                            s.push_str(black_box(CHUNK));
                        }
                        s
                    });
                }

                #[divan::bench(args = LENS)]
                fn guard_str(bencher: Bencher, n: usize) {
                    bencher.bench(|| {
                        let mut s = <$t>::new();
                        {
                            let mut m = s.mutate();
                            for _ in 0..black_box(n) / CHUNK.len() + 1 {
                                m.push_str(black_box(CHUNK));
                            }
                        }
                        s
                    });
                }
            }
        )*};
    }

    per_repr! {
        hip: HipStr<'static>;
        small: SmallStr<'static>;
        tiny: TinyStr;
    }
}

/// One operation on a value, called directly or through a guard entered for
/// that operation alone (`mutate().op()`): is the guard's entry and exit
/// worth it for a single call? Split by state (short inline, unique heap
/// with room, shared heap) and by operation kind (may grow, or stable and
/// shrinking). Each sample gets a fresh value; making and dropping it is not
/// timed.
mod single {
    use super::{Bencher, HipStr, LONG, SmallStr, TinyStr, black_box};

    const CHUNK: &str = "0123456789";

    macro_rules! states {
        ($t:ty) => {
            /// Short: inline.
            fn short() -> ($t, Option<$t>) {
                (<$t>::from("abc"), None)
            }

            /// Unique heap value with spare capacity.
            fn unique() -> ($t, Option<$t>) {
                let mut s = <$t>::with_capacity(LONG.len() + 64);
                s.push_str(LONG);
                (s, None)
            }

            /// Heap value shared with another handle (kept alive).
            fn shared() -> ($t, Option<$t>) {
                let s = <$t>::from(LONG);
                let other = s.clone();
                (s, Some(other))
            }
        };
    }

    macro_rules! op {
        ($state:ident, $direct:ident, $guard:ident, |$s:ident| $d:expr, |$m:ident| $g:expr) => {
            #[divan::bench]
            fn $direct(bencher: Bencher) {
                bencher
                    .with_inputs($state)
                    .bench_local_values(|(mut $s, other)| {
                        $d;
                        (black_box($s), other)
                    });
            }

            #[divan::bench]
            fn $guard(bencher: Bencher) {
                bencher
                    .with_inputs($state)
                    .bench_local_values(|(mut s, other)| {
                        {
                            let mut $m = s.mutate();
                            $g;
                        }
                        (black_box(s), other)
                    });
            }
        };
    }

    macro_rules! per_state {
        ($state:ident) => {
            mod $state {
                use super::*;

                /// Operations that may grow the value.
                mod grow {
                    use super::*;
                    op!(
                        $state,
                        push_direct,
                        push_guard,
                        |s| s.push(black_box('a')),
                        |m| m.push(black_box('a'))
                    );
                    op!(
                        $state,
                        push_str_direct,
                        push_str_guard,
                        |s| s.push_str(black_box(CHUNK)),
                        |m| m.push_str(black_box(CHUNK))
                    );
                }

                /// Operations that keep or shrink the length.
                mod stable {
                    use super::*;
                    op!(
                        $state,
                        upper_direct,
                        upper_guard,
                        |s| s.make_ascii_uppercase(),
                        |m| m.as_mut_str().make_ascii_uppercase()
                    );
                    op!($state, pop_direct, pop_guard, |s| black_box(s.pop()), |m| {
                        black_box(m.pop())
                    });
                    op!(
                        $state,
                        truncate_direct,
                        truncate_guard,
                        |s| s.truncate(black_box(s.len() / 2)),
                        |m| m.truncate(black_box(m.len() / 2))
                    );
                }
            }
        };
    }

    macro_rules! per_repr {
        ($($m:ident: $t:ty;)*) => {$(
            mod $m {
                use super::*;
                states!($t);
                per_state!(short);
                per_state!(unique);
                per_state!(shared);
            }
        )*};
    }

    per_repr! {
        hip: HipStr<'static>;
        small: SmallStr<'static>;
        tiny: TinyStr;
    }
}

/// `append` of a byte vector, against `Vec::append` and against the copy it
/// replaces. Into an empty value the source's buffer moves when it can
/// (unique value of any backend, adopted vector); shared and borrowed sources,
/// and appends to a non-empty value, copy. Short values are inline (copied
/// by nature), long ones on the heap.
mod append {
    use hipstr::{HipBytes, LocalHipBytes};

    use super::Bencher;

    const SIZES: &[usize] = &[8, 4096];
    static BYTES: [u8; 4096] = [b'x'; 4096];

    fn src(n: usize) -> HipBytes<'static> {
        HipBytes::from(&BYTES[..n])
    }

    /// Baseline: moves the buffer into an empty vector.
    #[divan::bench(args = SIZES)]
    fn vec(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (Vec::new(), BYTES[..n].to_vec()))
            .bench_values(|(mut a, mut o): (Vec<u8>, Vec<u8>)| {
                a.append(&mut o);
                (a, o)
            });
    }

    /// Control: what an append into an empty value did by copying.
    #[divan::bench(args = SIZES)]
    fn copy(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (HipBytes::default(), src(n)))
            .bench_values(|(mut a, mut o)| {
                a.extend_from_slice(&o);
                o.clear();
                (a, o)
            });
    }

    #[divan::bench(args = SIZES)]
    fn same_type(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (HipBytes::default(), src(n)))
            .bench_values(|(mut a, mut o)| {
                a.append(&mut o);
                (a, o)
            });
    }

    #[divan::bench(args = SIZES)]
    fn same_type_guard(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (HipBytes::default(), src(n)))
            .bench_values(|(mut a, mut o)| {
                a.mutate().append(&mut o);
                (a, o)
            });
    }

    #[divan::bench(args = SIZES)]
    fn other_backend(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (HipBytes::default(), LocalHipBytes::from(&BYTES[..n])))
            .bench_values(|(mut a, mut o)| {
                a.append(&mut o);
                (a, o)
            });
    }

    #[divan::bench(args = SIZES)]
    fn from_vec(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (HipBytes::default(), BYTES[..n].to_vec()))
            .bench_values(|(mut a, mut o)| {
                a.append(&mut o);
                (a, o)
            });
    }

    /// The target shares the source's buffer (no copy).
    #[divan::bench(args = SIZES)]
    fn shared(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| {
                let o = src(n);
                (HipBytes::default(), o.clone(), o)
            })
            .bench_values(|(mut a, mut o, keep)| {
                a.append(&mut o);
                (a, o, keep)
            });
    }

    /// The guard copies a shared buffer (it needs its own).
    #[divan::bench(args = SIZES)]
    fn shared_guard(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| {
                let o = src(n);
                (HipBytes::default(), o.clone(), o)
            })
            .bench_values(|(mut a, mut o, keep)| {
                a.mutate().append(&mut o);
                (a, o, keep)
            });
    }

    /// Copied: the borrow cannot follow.
    #[divan::bench(args = SIZES)]
    fn borrowed(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (HipBytes::default(), HipBytes::borrowed(&BYTES[..n])))
            .bench_values(|(mut a, mut o)| {
                a.append(&mut o);
                (a, o)
            });
    }

    /// Into a non-empty value: copies, like `Vec::append`.
    #[divan::bench(args = SIZES)]
    fn nonempty(bencher: Bencher, n: usize) {
        bencher
            .with_inputs(|| (src(4096), src(n)))
            .bench_values(|(mut a, mut o)| {
                a.append(&mut o);
                (a, o)
            });
    }
}

/// Values the library builds itself (case mapping, replacement, UTF-16
/// decoding), short (inline) and long (heap), per representation. These used
/// to go through a `String` that was then adopted (Wide) or copied (Small,
/// Tiny).
mod built {
    use super::{Bencher, HipStr, LONG, SmallStr, TinyStr, black_box};

    const SHORT: &str = "Ab Cd!";
    const UNICODE: &str = "Ünïcödé text, long enough for the heap of every repr";

    macro_rules! per_repr {
        ($($m:ident: $t:ty),*) => {$(
            mod $m {
                use super::*;

                #[divan::bench(args = [SHORT, LONG, UNICODE])]
                fn to_lowercase(bencher: Bencher, s: &str) {
                    let v = <$t>::from(s);
                    bencher.bench(|| black_box(&v).to_lowercase());
                }

                #[divan::bench(args = [SHORT, LONG, UNICODE])]
                fn to_uppercase(bencher: Bencher, s: &str) {
                    let v = <$t>::from(s);
                    bencher.bench(|| black_box(&v).to_uppercase());
                }

                #[divan::bench(args = [SHORT, LONG, UNICODE])]
                fn replace(bencher: Bencher, s: &str) {
                    let v = <$t>::from(s);
                    bencher.bench(|| black_box(&v).replace(' ', "__"));
                }

                #[divan::bench(args = [SHORT, LONG, UNICODE])]
                fn from_utf16(bencher: Bencher, s: &str) {
                    let u: Vec<u16> = s.encode_utf16().collect();
                    bencher.bench(|| <$t>::from_utf16_lossy(black_box(&u)));
                }
            }
        )*};
    }

    per_repr!(wide: HipStr, small: SmallStr, tiny: TinyStr);
}
