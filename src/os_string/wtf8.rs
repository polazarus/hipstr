//! Joining OS strings on Windows (see the [`windows`] page, "Joining two OS
//! strings"); compiled for tests on every platform.
//!
//! [`windows`]: super::windows

#![allow(
    clippy::inline_always,
    reason = "measured: `#[inline]` leaves `classify`, `last` and `first` out of line, \
              and the WTF-8 pair case 50% slower"
)]

use alloc::vec::Vec;

use crate::buf::Buf;
use crate::enc;
use crate::inline::{CapacityError, Inline};

/// How to append a tail to a head (see [`junction`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Junction {
    /// The plain concatenation is well-formed.
    Concat,
    /// Replace the WTF-8 high surrogate ending the head and the low one
    /// starting the tail (three bytes each) with this character.
    Pair([u8; 4]),
    /// Not a form this module knows: let `OsString::push` join
    /// `head[head_start..]` and `tail[..tail_end]`, the bytes between the
    /// last valid UTF-8 character of the head and the first one of the
    /// tail, and put the result between `head[..head_start]` and
    /// `tail[tail_end..]`.
    Std { head_start: usize, tail_end: usize },
}

/// One edge of the junction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edge {
    /// Nothing, or a whole, valid UTF-8 character.
    Char,
    /// A WTF-8 high surrogate (`ED A0..AF xx`), with its value.
    High(u16),
    /// A WTF-8 low surrogate (`ED B0..BF xx`), with its value.
    Low(u16),
    /// Anything else.
    Unknown,
}

/// Classifies one whole sequence `seq`, its lead byte first, by the UTF-8
/// byte ranges (no overlong forms, nothing above U+10FFFF), WTF-8 surrogates
/// apart. Always inlined: the callers pass arrays of a known length, which
/// leaves only the arms of that length.
#[inline(always)]
const fn classify(seq: &[u8]) -> Edge {
    match *seq {
        [0x00..=0x7F]
        | [0xC2..=0xDF, 0x80..=0xBF]
        | [0xE0, 0xA0..=0xBF, 0x80..=0xBF]
        | [0xE1..=0xEC | 0xEE..=0xEF, 0x80..=0xBF, 0x80..=0xBF]
        | [0xED, 0x80..=0x9F, 0x80..=0xBF]
        | [0xF0, 0x90..=0xBF, 0x80..=0xBF, 0x80..=0xBF]
        | [0xF1..=0xF3, 0x80..=0xBF, 0x80..=0xBF, 0x80..=0xBF]
        | [0xF4, 0x80..=0x8F, 0x80..=0xBF, 0x80..=0xBF] => Edge::Char,
        [0xED, b1 @ 0xA0..=0xBF, b2 @ 0x80..=0xBF] => {
            let value = 0xD000 | ((b1 & 0x3F) as u16) << 6 | (b2 & 0x3F) as u16;
            if b1 < 0xB0 {
                Edge::High(value)
            } else {
                Edge::Low(value)
            }
        }
        _ => Edge::Unknown,
    }
}

/// The last sequence of `head`: from its last byte that is not a
/// continuation byte (`80..BF`), at most three back.
#[inline(always)]
const fn last(head: &[u8]) -> Edge {
    match *head {
        [] | [.., 0x00..=0x7F] => Edge::Char,
        [.., a @ 0xC0..=0xFF] => classify(&[a]),
        [.., a @ (0x00..=0x7F | 0xC0..=0xFF), b] => classify(&[a, b]),
        [.., a @ (0x00..=0x7F | 0xC0..=0xFF), b, c] => classify(&[a, b, c]),
        [.., a, b, c, d] => classify(&[a, b, c, d]),
        _ => Edge::Unknown,
    }
}

/// The first sequence of `tail`, as long as its lead byte says.
#[inline(always)]
const fn first(tail: &[u8]) -> Edge {
    match *tail {
        [] | [0x00..=0x7F, ..] => Edge::Char,
        [a @ 0xC0..=0xDF, b, ..] => classify(&[a, b]),
        [a @ 0xE0..=0xEF, b, c, ..] => classify(&[a, b, c]),
        [a @ 0xF0..=0xFF, b, c, d, ..] => classify(&[a, b, c, d]),
        _ => Edge::Unknown,
    }
}

/// The UTF-8 encoding of the supplementary character of a pair.
#[allow(
    clippy::cast_possible_truncation,
    reason = "each value is masked to fit its byte"
)]
const fn pair(high: u16, low: u16) -> [u8; 4] {
    let c = 0x10000 + ((high as u32 - 0xD800) << 10) + (low as u32 - 0xDC00);
    [
        0xF0 | (c >> 18) as u8,
        0x80 | (c >> 12 & 0x3F) as u8,
        0x80 | (c >> 6 & 0x3F) as u8,
        0x80 | (c & 0x3F) as u8,
    ]
}

/// How to append `tail` to `head`, two encoded OS strings, as
/// `OsString::push` does:
///
/// - whole characters and WTF-8 surrogates on both sides: concatenate,
///   except a high surrogate followed by a low one, which become one
///   four-byte character;
/// - anything else, which std's WTF-8 never produces (such as the split
///   surrogate halves of OMG-WTF-8): leave the bytes that are not valid
///   UTF-8 on each side to std.
///
/// Inlined into the callers for the ASCII case, which only compares two
/// bytes; the rest reads at most the last four bytes of `head` and the
/// first four of `tail`, except to find the windows left to std. Those are
/// cut next to a valid UTF-8 character, or at an end, which std allows
/// whatever the encoding.
#[inline]
pub fn junction(head: &[u8], tail: &[u8]) -> Junction {
    if head.last().is_none_or(u8::is_ascii) && tail.first().is_none_or(u8::is_ascii) {
        Junction::Concat
    } else {
        non_ascii_junction(head, tail)
    }
}

/// [`junction`], when an edge is not ASCII.
#[inline(never)]
const fn non_ascii_junction(head: &[u8], tail: &[u8]) -> Junction {
    match (last(head), first(tail)) {
        (Edge::High(high), Edge::Low(low)) => Junction::Pair(pair(high, low)),
        (Edge::Unknown, _) | (_, Edge::Unknown) => Junction::Std {
            // the nearest valid characters (`Char` at both ends)
            head_start: {
                let mut rest = head;
                while let ([init @ .., _], Edge::High(_) | Edge::Low(_) | Edge::Unknown) =
                    (rest, last(rest))
                {
                    rest = init;
                }
                rest.len()
            },
            tail_end: {
                let mut rest = tail;
                while let ([_, more @ ..], Edge::High(_) | Edge::Low(_) | Edge::Unknown) =
                    (rest, first(rest))
                {
                    rest = more;
                }
                tail.len() - rest.len()
            },
        },
        _ => Junction::Concat,
    }
}

/// std's join of two windows of OS strings (see [`Junction::Std`]): a
/// throwaway `OsString`.
#[cfg(any(windows, target_os = "uefi"))]
pub fn std_join(head: &[u8], tail: &[u8]) -> Vec<u8> {
    use std::ffi::OsStr;
    // SAFETY: windows cut next to a valid UTF-8 character or at an end, which
    // std allows
    let mut joined = unsafe { OsStr::from_encoded_bytes_unchecked(head) }.to_os_string();
    // SAFETY: same
    joined.push(unsafe { OsStr::from_encoded_bytes_unchecked(tail) });
    joined.into_encoded_bytes()
}

/// What replaces the edges of the head and the tail (see [`plan`]).
enum Middle {
    /// Nothing: the bytes are concatenated.
    Empty,
    /// The character of a WTF-8 pair.
    Pair([u8; 4]),
    /// std's join of the windows.
    Joined(Vec<u8>),
}

impl Middle {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Empty => &[],
            Self::Pair(c) => c,
            Self::Joined(joined) => joined,
        }
    }
}

/// How to append `tail` to `head`: keep `head[..keep]`, then the middle,
/// then `tail[from..]`.
fn plan(
    head: &[u8],
    tail: &[u8],
    std_join: impl FnOnce(&[u8], &[u8]) -> Vec<u8>,
) -> (usize, Middle, usize) {
    match junction(head, tail) {
        Junction::Concat => (head.len(), Middle::Empty, 0),
        Junction::Pair(c) => (head.len() - 3, Middle::Pair(c), 3),
        Junction::Std {
            head_start,
            tail_end,
        } => (
            head_start,
            Middle::Joined(std_join(&head[head_start..], &tail[..tail_end])),
            tail_end,
        ),
    }
}

/// Appends `tail` to `b` as [`junction`] says, with `std_join` for the
/// windows left to std.
///
/// # Safety
///
/// `tail` must be the bytes of an OS string, and `std_join` must return the
/// bytes of std's join of two OS strings (such as [`std_join`]).
pub unsafe fn push<B: Buf<E = enc::OsStr>>(
    b: &mut B,
    tail: &[u8],
    std_join: impl FnOnce(&[u8], &[u8]) -> Vec<u8>,
) {
    let (keep, middle, from) = plan(b.bytes(), tail, std_join);
    // SAFETY: cut next to a valid UTF-8 character, at an end, or around WTF-8
    // surrogates; joined by std or replaced by their character (precondition)
    unsafe {
        b.truncate_bytes(keep);
        b.push_bytes(middle.as_slice());
        b.push_bytes(&tail[from..]);
    }
}

/// [`push`] for an inline OS string: unchanged if the result does not fit.
///
/// # Errors
///
/// [`CapacityError`] if the result does not fit.
///
/// # Safety
///
/// As [`push`].
pub unsafe fn try_push_inline<const N: usize>(
    s: &mut Inline<enc::OsStr, N>,
    tail: &[u8],
    std_join: impl FnOnce(&[u8], &[u8]) -> Vec<u8>,
) -> Result<(), CapacityError> {
    let (keep, middle, from) = plan(s.as_encoded_bytes(), tail, std_join);
    let (middle, rest) = (middle.as_slice(), &tail[from..]);
    if keep + middle.len() + rest.len() > Inline::<enc::OsStr, N>::capacity() {
        return Err(CapacityError);
    }
    // SAFETY: as in `push`; the result fits (checked)
    unsafe {
        s.truncate_bytes(keep);
        let _ = s.try_insert_bytes(keep, middle);
        let _ = s.try_insert_bytes(keep + middle.len(), rest);
    }
    Ok(())
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests;
