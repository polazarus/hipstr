//! The joiner on every platform: WTF-8 (std's encoding) is joined here,
//! anything else is left to std.

use alloc::vec::Vec;

use super::*;

/// U+1F600 = D83D DE00 = F0 9F 98 80.
const GRIN: [u8; 4] = [0xF0, 0x9F, 0x98, 0x80];
/// WTF-8 lone surrogates D83D and DE00.
const HI: [u8; 3] = [0xED, 0xA0, 0xBD];
const LO: [u8; 3] = [0xED, 0xB8, 0x80];

/// The WTF-8 encoding of a lone surrogate.
#[allow(
    clippy::cast_possible_truncation,
    reason = "each value is masked to fit its byte"
)]
const fn surrogate(u: u16) -> [u8; 3] {
    [0xED, 0x80 | (u >> 6 & 0x3F) as u8, 0x80 | (u & 0x3F) as u8]
}

/// The WTF-8 encoding of `units` (what `OsString::from_wide` gives).
fn wtf8(units: &[u16]) -> Vec<u8> {
    let mut out = Vec::new();
    for item in char::decode_utf16(units.iter().copied()) {
        match item {
            Ok(c) => out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes()),
            Err(e) => out.extend_from_slice(&surrogate(e.unpaired_surrogate())),
        }
    }
    out
}

/// `head` followed by `tail` as `junction` says; `None` when left to std.
fn join(head: &[u8], tail: &[u8]) -> Option<Vec<u8>> {
    match junction(head, tail) {
        Junction::Concat => Some([head, tail].concat()),
        Junction::Pair(c) => Some([&head[..head.len() - 3], &c, &tail[3..]].concat()),
        Junction::Std { .. } => None,
    }
}

/// Every pair of short UTF-16 sequences, in WTF-8: joined here, to the
/// WTF-8 of their concatenation (what `OsString::push` gives).
#[test]
fn wtf8_pairs_match_the_model() {
    // ASCII, two-, three- and four-byte scalars, the halves of U+1F600, the
    // ends of the surrogate ranges
    const UNITS: [u16; 8] = [0x61, 0xE9, 0x65E5, 0xD83D, 0xDE00, 0xD800, 0xDFFF, 0xDBFF];
    let mut seqs: Vec<Vec<u16>> = Vec::from([Vec::new(), Vec::from([0xD83D, 0xDE00])]);
    for len in 1..=2_u32 {
        for mut n in 0..UNITS.len().pow(len) {
            let mut seq = Vec::new();
            for _ in 0..len {
                seq.push(UNITS[n % UNITS.len()]);
                n /= UNITS.len();
            }
            seqs.push(seq);
        }
    }
    for head in &seqs {
        for tail in &seqs {
            let expected = wtf8(&[head.as_slice(), tail.as_slice()].concat());
            assert_eq!(
                join(&wtf8(head), &wtf8(tail)),
                Some(expected),
                "{head:x?} + {tail:x?}"
            );
        }
    }
}

/// Every supplementary character, from its two WTF-8 surrogates; its
/// OMG-WTF-8 split halves are left to std.
#[test]
fn every_pair() {
    // (a sample under Miri)
    let step = if cfg!(miri) { 0x1001 } else { 1 };
    for c in (0x10000..=0x10_FFFF)
        .step_by(step)
        .filter_map(char::from_u32)
    {
        let utf8 = c.encode_utf8(&mut [0; 4]).as_bytes().to_vec();
        let mut units = [0; 2];
        c.encode_utf16(&mut units);
        let (hi, lo) = (surrogate(units[0]), surrogate(units[1]));
        assert_eq!(
            junction(&hi, &lo),
            Junction::Pair(utf8[..].try_into().unwrap()),
            "{c:?}"
        );
        let (split_hi, split_lo) = (&utf8[..3], &utf8[1..]);
        // whole windows to std, but `x`
        for (head, tail, tail_end) in [
            (split_hi, &lo[..], 3),
            (&hi[..], split_lo, 3),
            (split_hi, b"x", 0),
        ] {
            let std = Junction::Std {
                head_start: 0,
                tail_end,
            };
            assert_eq!(junction(head, tail), std, "{c:?}");
        }
        let std = Junction::Std {
            head_start: 1,
            tail_end: 3,
        };
        assert_eq!(junction(b"x", split_lo), std, "{c:?}");
    }
}

/// Edges that are neither whole valid characters nor WTF-8 surrogates.
#[test]
fn unknown_edges_are_left_to_std() {
    for head in [
        &GRIN[..3],                // truncated (an OMG-WTF-8 split high)
        &[0x80, 0x80, 0x80, 0x80], // no lead byte in reach
        &[0xC3, 0xA9, 0x80],       // too many continuation bytes
        &[0xE0, 0x80, 0x80],       // overlong
        &[0xFF],                   // not a lead byte
    ] {
        assert!(
            matches!(junction(head, b"x"), Junction::Std { tail_end: 0, .. }),
            "{head:x?}"
        );
        assert!(
            matches!(junction(head, b""), Junction::Std { tail_end: 0, .. }),
            "{head:x?}"
        );
    }
    for tail in [
        &GRIN[1..],          // a continuation byte first (a split low)
        &GRIN[..3],          // truncated
        &[0xE0, 0x80, 0x80], // overlong
        &[0xFF],             // not a lead byte
    ] {
        assert!(
            matches!(junction(b"x", tail), Junction::Std { head_start: 1, .. }),
            "{tail:x?}"
        );
        assert!(
            matches!(junction(b"", tail), Junction::Std { head_start: 0, .. }),
            "{tail:x?}"
        );
    }
}

#[test]
fn concat_and_pair_in_context() {
    assert_eq!(join(b"", b""), Some(Vec::new()));
    assert_eq!(join(&GRIN, &GRIN), Some([GRIN, GRIN].concat()));
    assert_eq!(join(&HI, &HI), Some([HI, HI].concat()));
    assert_eq!(join(&LO, &HI), Some([LO, HI].concat()));
    let head = ["日".as_bytes(), &HI].concat();
    let tail = [&LO[..], "é".as_bytes()].concat();
    assert_eq!(
        join(&head, &tail),
        Some(["日".as_bytes(), &GRIN, "é".as_bytes()].concat())
    );
    assert_eq!(classify(&HI), Edge::High(0xD83D));
    assert_eq!(classify(&LO), Edge::Low(0xDE00));
    assert_eq!(pair(0xD83D, 0xDE00), GRIN);
}

/// The windows left to std stop at the nearest valid UTF-8 characters, on
/// each side: only the bytes that are not UTF-8 are copied.
#[test]
fn std_windows_stop_at_utf8() {
    let split_hi = &GRIN[..3];
    let split_lo = &GRIN[1..];
    let head = ["ab日".as_bytes(), &HI, split_hi].concat();
    let tail = [split_lo, &LO, "é!".as_bytes()].concat();
    // `ab日` (5 bytes) and `é!` stay; both surrogate runs go to std
    assert_eq!(
        junction(&head, &tail),
        Junction::Std {
            head_start: 5,
            tail_end: 6
        }
    );
    // no UTF-8 at all: everything
    assert_eq!(
        junction(&[HI, HI].concat(), split_lo),
        Junction::Std {
            head_start: 0,
            tail_end: 3
        }
    );
    // a lone continuation byte is not a character
    assert_eq!(
        junction(&[b'a', 0x80], &[0x80, b'b']),
        Junction::Std {
            head_start: 1,
            tail_end: 1
        }
    );
}

/// `classify` agrees with `core::str::from_utf8` on every sequence of up to
/// three bytes (a sample of four), WTF-8 surrogates apart.
#[test]
fn classify_matches_from_utf8() {
    let check = |seq: &[u8]| {
        let expected = match *seq {
            [0xED, 0xA0..=0xBF, 0x80..=0xBF] => return,
            _ if core::str::from_utf8(seq).is_ok_and(|s| s.chars().count() == 1) => Edge::Char,
            _ => Edge::Unknown,
        };
        assert_eq!(classify(seq), expected, "{seq:x?}");
    };
    let some = [0x00, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xFF];
    let all: Vec<u8> = (0..=0xFF).collect();
    // (a sample under Miri)
    let many = if cfg!(miri) { &some[..] } else { &all[..] };
    for &a in &all {
        check(&[a]);
        for &b in many {
            check(&[a, b]);
            for &c in many {
                check(&[a, b, c]);
            }
            for c in some {
                for d in some {
                    check(&[a, b, c, d]);
                }
            }
        }
    }
    // a WTF-8 surrogate needs its three bytes to be a sequence
    assert_eq!(first(&[0xED, 0xA0, b'x']), Edge::Unknown);
    assert_eq!(last(&[b'x', 0xA0, 0x80]), Edge::Unknown);
}
