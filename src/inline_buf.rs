//! Inline byte buffers: the bytes and a one-byte tagged length, within the
//! value (`WORDS` machine words).
//!
//! The tagged length shares a word with the bytes:
//!
//! - **low** layouts (`HIGH = false`) keep it in the least significant byte of
//!   the first word, with bit 0 set: an aligned pointer in that word has bit 0
//!   clear, so the two are told apart;
//! - **high** layouts (`HIGH = true`) keep it in the most significant byte of
//!   the last word, with its two top bits set, so that the first word can
//!   hold any (even unaligned) pointer.
//!
//! In memory, the length byte is therefore the first or the last byte of the
//! value, depending on the layout and the endianness; the bytes fill the
//! rest. Every byte is always initialized (zeroes past the length).

#![allow(
    clippy::redundant_pub_crate,
    reason = "crate-internal items are marked `pub(crate)`, not `pub`"
)]

/// An inline buffer of `WORDS` words, holding up to `WORDS * size_of::<usize>() - 1`
/// bytes.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub(crate) struct Inline<const WORDS: usize, const HIGH: bool>([usize; WORDS]);

/// The 3-word buffer (23 bytes on 64-bit).
#[cfg(feature = "hip")]
pub(crate) type Basic = Inline<3, false>;
/// The 2-word buffer, its tag in the top bits (15 bytes on 64-bit).
#[cfg(feature = "small")]
pub(crate) type Small = Inline<2, true>;
/// The 1-word buffer (7 bytes on 64-bit).
#[cfg(feature = "tiny")]
pub(crate) type Tiny = Inline<1, false>;

const W: usize = size_of::<usize>();

/// Little-endian value of the `m` bytes at `p`, zero
/// extended, without a byte-wise copy: two (possibly overlapping) loads.
///
/// # Safety
///
/// `p` valid for reads of `m` bytes, `1 <= m <= size_of::<usize>()`.
#[inline]
const unsafe fn load_le(p: *const u8, m: usize) -> usize {
    macro_rules! pair {
        ($t:ty) => {{
            const N: usize = size_of::<$t>();
            // SAFETY: `N <= m`: both reads are in bounds
            let (lo, hi) = unsafe {
                (
                    <$t>::from_le_bytes(p.cast::<[u8; N]>().read_unaligned()),
                    <$t>::from_le_bytes(p.add(m - N).cast::<[u8; N]>().read_unaligned()),
                )
            };
            // overlapping bytes have the same value in both halves
            lo as usize | (hi as usize) << ((m - N) * 8)
        }};
    }
    if m == W {
        // SAFETY: precondition
        usize::from_le_bytes(unsafe { p.cast::<[u8; W]>().read_unaligned() })
    } else if W == 8 && m >= 4 {
        pair!(u32)
    } else if m >= 2 {
        pair!(u16)
    } else {
        debug_assert!(m == 1);
        // SAFETY: precondition
        unsafe { p.read() as usize }
    }
}

#[cfg(all(target_pointer_width = "64", target_endian = "little"))]
#[inline]
const unsafe fn load_u64(p: *const u8) -> usize {
    // SAFETY: caller guarantees eight readable bytes
    usize::from_le_bytes(unsafe { p.cast::<[u8; 8]>().read_unaligned() })
}

#[cfg(all(target_pointer_width = "64", target_endian = "little"))]
#[inline]
const unsafe fn load_u32(p: *const u8) -> usize {
    // SAFETY: caller guarantees four readable bytes
    u32::from_le_bytes(unsafe { p.cast::<[u8; 4]>().read_unaligned() }) as usize
}

#[cfg(all(target_pointer_width = "64", target_endian = "little"))]
#[inline]
const unsafe fn load_u16(p: *const u8) -> usize {
    // SAFETY: caller guarantees two readable bytes
    u16::from_le_bytes(unsafe { p.cast::<[u8; 2]>().read_unaligned() }) as usize
}

/// Packs up to seven bytes into the low bytes of a word (little-endian).
///
/// # Safety
///
/// `len <= 7` and `p` is valid for reads of `len` bytes.
#[cfg(all(target_pointer_width = "64", target_endian = "little"))]
#[inline]
const unsafe fn pack_le(p: *const u8, len: usize) -> usize {
    debug_assert!(len <= 7);
    if len >= 4 {
        // SAFETY: `len >= 4`, both four-byte reads are in bounds
        let (head, tail) = unsafe { (load_u32(p), load_u32(p.add(len - 4))) };
        head | (tail << ((len - 4) * 8))
    } else if len >= 2 {
        // SAFETY: `len >= 2`, both two-byte reads are in bounds
        let (head, tail) = unsafe { (load_u16(p), load_u16(p.add(len - 2))) };
        head | (tail << ((len - 2) * 8))
    } else if len == 1 {
        // SAFETY: one byte in bounds
        unsafe { *p as usize }
    } else {
        0
    }
}

/// Fast little-endian 64-bit construction for the three concrete layouts.
///
/// # Safety
///
/// Caller checked `len <= CAPACITY` for `WORDS`/`HIGH`; `src` is valid for
/// `len` bytes.
#[cfg(all(target_pointer_width = "64", target_endian = "little"))]
#[inline]
const unsafe fn fast_words<const WORDS: usize, const HIGH: bool>(
    src: *const u8,
    len: usize,
    tag: u8,
) -> [usize; WORDS] {
    let mut out = [0usize; WORDS];
    let tag = tag as usize;
    // SAFETY: every read is within `src..src + len` (precondition), as the
    // comment of each branch details
    unsafe {
        if WORDS == 3 && !HIGH {
            let (w0, w1, w2);
            if len >= 16 {
                // SAFETY: at least 16 bytes available; the tail read ends at
                // `len` (8 bytes starting at `len - 8`), and `src + 7` plus
                // eight bytes is within `len`.
                w0 = (load_u64(src) << 8) | tag;
                w1 = load_u64(src.add(7));
                let tail = load_u64(src.add(len - 8));
                w2 = tail >> ((23 - len) * 8);
            } else if len >= 8 {
                // SAFETY: at least eight bytes available
                w0 = (load_u64(src) << 8) | tag;
                let tail = load_u64(src.add(len - 8));
                w1 = tail >> ((15 - len) * 8);
                w2 = 0;
            } else {
                w0 = (pack_le(src, len) << 8) | tag;
                w1 = 0;
                w2 = 0;
            }
            out[0] = w0;
            out[1] = w1;
            out[2] = w2;
        } else if WORDS == 2 && HIGH {
            let tag_word = tag << 56;
            let (w0, w1);
            if len >= 8 {
                // SAFETY: at least eight bytes available
                w0 = load_u64(src);
                let tail = load_u64(src.add(len - 8));
                let high = if len == 8 {
                    0
                } else {
                    tail >> ((16 - len) * 8)
                };
                w1 = high | tag_word;
            } else {
                w0 = pack_le(src, len);
                w1 = tag_word;
            }
            out[0] = w0;
            out[1] = w1;
        } else {
            debug_assert!(WORDS == 1 && !HIGH);
            out[0] = (pack_le(src, len) << 8) | tag;
        }
    }
    out
}

impl<const WORDS: usize, const HIGH: bool> Inline<WORDS, HIGH> {
    /// Size in bytes.
    const SIZE: usize = WORDS * W;

    /// Maximal length.
    pub(crate) const CAPACITY: usize = Self::SIZE - 1;

    /// Whether the length byte is the first byte in memory (otherwise the
    /// last): the low byte of the first word on little endian, the high byte
    /// of the first word on big endian.
    const LEN_FIRST: bool = HIGH == cfg!(target_endian = "big");

    /// Offset of the length byte.
    const LEN_OFFSET: usize = if Self::LEN_FIRST { 0 } else { Self::SIZE - 1 };

    /// Offset of the bytes.
    const DATA_OFFSET: usize = if Self::LEN_FIRST { 1 } else { 0 };

    const CHECK: () = {
        assert!(WORDS >= 1 && WORDS <= 4);
        // the tagged length must fit its byte
        assert!(Self::CAPACITY <= if HIGH { 0x3F } else { 0x7F });
    };

    /// The length byte for `len`.
    ///
    /// `len` is at most `WORDS * 8 - 1` (23 for the 3-word layout), so the cast
    /// cannot truncate.
    #[inline]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "the length is bounded by the word count"
    )]
    const fn tag(len: usize) -> u8 {
        if HIGH {
            len as u8 | 0b1100_0000
        } else {
            (len as u8) << 1 | 1
        }
    }

    /// The empty buffer.
    #[inline]
    pub(crate) const fn new() -> Self {
        // SAFETY: zero bytes always fit.
        unsafe { Self::from_slice_copy_unchecked(&[]) }
    }

    /// Copies `bytes`, in a `const` context too.
    ///
    /// The value is built in registers, word by word, then stored as whole
    /// words: writing the bytes and the length to memory and reading the
    /// value back as words would stall store-to-load forwarding (~25 cycles).
    /// The memory image, read as a little-endian integer, is
    /// `bytes << (8 * DATA_OFFSET) | tag << (8 * LEN_OFFSET)`; each word is
    /// stored in native order (`from_le`), so it works on big endian too.
    ///
    /// # Panics
    ///
    /// Panics if `bytes` is longer than [`CAPACITY`](Self::CAPACITY).
    #[inline]
    #[track_caller]
    pub(crate) const fn from_slice_copy(bytes: &[u8]) -> Self {
        let () = Self::CHECK;
        assert!(bytes.len() <= Self::CAPACITY, "too long to be inlined");
        // SAFETY: length checked just above.
        unsafe { Self::from_slice_copy_unchecked(bytes) }
    }

    /// Copies `bytes` without checking that they fit.
    ///
    /// # Safety
    ///
    /// `bytes.len() <= Self::CAPACITY`.
    #[inline]
    pub(crate) const unsafe fn from_slice_copy_unchecked(bytes: &[u8]) -> Self {
        let len = bytes.len();
        debug_assert!(len <= Self::CAPACITY);
        if len == 0 {
            let mut out = [0usize; WORDS];
            out[Self::LEN_OFFSET / W] = (Self::tag(0) as usize) << (8 * (Self::LEN_OFFSET % W));
            // Match the slow path's native-endian storage (a no-op on LE).
            let mut k = 0;
            while k < WORDS {
                out[k] = usize::from_le(out[k]);
                k += 1;
            }
            return Self(out);
        }
        #[cfg(all(target_pointer_width = "64", target_endian = "little"))]
        {
            let src = bytes.as_ptr();
            if matches!((WORDS, HIGH), (3 | 1, false) | (2, true)) {
                // SAFETY: `len <= CAPACITY` and `src` is valid for `len`
                // bytes, and this is one of the concrete layouts.
                return Self(unsafe { fast_words::<WORDS, HIGH>(src, len, Self::tag(len)) });
            }
        }

        Self::from_slice_copy_slow(bytes)
    }

    /// Generic word-by-word fallback, kept out of the hot inline path on
    /// little-endian 64-bit targets.
    #[cfg_attr(
        all(target_pointer_width = "64", target_endian = "little"),
        cold,
        inline(never)
    )]
    #[cfg_attr(
        not(all(target_pointer_width = "64", target_endian = "little")),
        inline
    )]
    const fn from_slice_copy_slow(bytes: &[u8]) -> Self {
        let len = bytes.len();
        let src = bytes.as_ptr();

        // bytes as little-endian limbs, zero extended
        let mut limbs = [0usize; WORDS];
        let mut k = 0;
        while k * W < len {
            let m = if len - k * W < W { len - k * W } else { W };
            // SAFETY: `k * W + m <= len` bytes readable
            limbs[k] = unsafe { load_le(src.add(k * W), m) };
            k += 1;
        }
        // shift by the data offset (0 or 1 byte)
        if Self::DATA_OFFSET == 1 {
            let mut k = WORDS;
            while k > 0 {
                k -= 1;
                let carry = if k > 0 {
                    limbs[k - 1] >> (8 * (W - 1))
                } else {
                    0
                };
                limbs[k] = (limbs[k] << 8) | carry;
            }
        }
        // the length byte
        limbs[Self::LEN_OFFSET / W] |= (Self::tag(len) as usize) << (8 * (Self::LEN_OFFSET % W));
        // native order
        let mut k = 0;
        while k < WORDS {
            limbs[k] = usize::from_le(limbs[k]);
            k += 1;
        }
        Self(limbs)
    }

    #[inline]
    const fn byte_ptr(&self) -> *const u8 {
        (&raw const self.0).cast()
    }

    /// The length.
    #[inline]
    pub(crate) const fn len(&self) -> usize {
        // SAFETY: in bounds, initialized
        let tag = unsafe { self.byte_ptr().add(Self::LEN_OFFSET).read() };
        if HIGH {
            (tag & 0b0011_1111) as usize
        } else {
            (tag >> 1) as usize
        }
    }

    /// Sets the length.
    ///
    /// # Safety
    ///
    /// `len <= CAPACITY` (every byte is initialized, so no other condition).
    #[inline]
    pub(crate) const unsafe fn set_len(&mut self, len: usize) {
        debug_assert!(len <= Self::CAPACITY);
        // SAFETY: in bounds
        unsafe {
            (&raw mut self.0)
                .cast::<u8>()
                .add(Self::LEN_OFFSET)
                .write(Self::tag(len));
        };
    }

    /// Raw pointer to the bytes.
    #[inline]
    pub(crate) const fn as_ptr(&self) -> *const u8 {
        // SAFETY: in bounds
        unsafe { self.byte_ptr().add(Self::DATA_OFFSET) }
    }

    /// Raw mutable pointer to the bytes (`CAPACITY` of them, all initialized).
    #[inline]
    pub(crate) const fn as_mut_ptr(&mut self) -> *mut u8 {
        // SAFETY: in bounds
        unsafe { (&raw mut self.0).cast::<u8>().add(Self::DATA_OFFSET) }
    }

    /// The bytes.
    #[inline]
    pub(crate) const fn as_slice(&self) -> &[u8] {
        // SAFETY: `len <= CAPACITY` initialized bytes
        unsafe { core::slice::from_raw_parts(self.as_ptr(), self.len()) }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    #![allow(
        clippy::cast_possible_truncation,
        reason = "test idioms: test data wraps on purpose"
    )]

    use super::*;

    fn every_length<const WORDS: usize, const HIGH: bool>() {
        let src: [u8; 32] = core::array::from_fn(|i| i as u8 + 1);
        for len in 0..=Inline::<WORDS, HIGH>::CAPACITY {
            let mut b = Inline::<WORDS, HIGH>::from_slice_copy(&src[..len]);
            assert_eq!(b.as_slice(), &src[..len], "{WORDS} {HIGH} {len}");
            // SAFETY: in bounds
            unsafe {
                b.as_mut_ptr().write(0xAA);
                b.set_len(len.max(1));
            }
            assert_eq!(b.as_slice()[0], 0xAA);
        }
    }

    #[test]
    fn layouts() {
        assert_eq!(Basic::CAPACITY, 3 * W - 1);
        assert_eq!(Small::CAPACITY, 2 * W - 1);
        assert_eq!(Tiny::CAPACITY, W - 1);
        every_length::<3, false>();
        every_length::<2, true>();
        every_length::<1, false>();
    }

    /// The generic fallback, the only path off little-endian 64-bit
    /// targets, builds the same words as the fast path.
    #[test]
    fn slow_path_matches_fast_path() {
        fn check<const WORDS: usize, const HIGH: bool>() {
            let src: [u8; 32] = core::array::from_fn(|i| i as u8 + 1);
            for len in 0..=Inline::<WORDS, HIGH>::CAPACITY {
                let fast = Inline::<WORDS, HIGH>::from_slice_copy(&src[..len]);
                let slow = Inline::<WORDS, HIGH>::from_slice_copy_slow(&src[..len]);
                assert_eq!(fast.0, slow.0, "{WORDS} {HIGH} {len}");
            }
        }
        check::<3, false>();
        check::<2, true>();
        check::<1, false>();
    }

    /// Layouts no representation uses take the fallback on every target.
    #[test]
    fn other_layouts() {
        every_length::<2, false>();
        every_length::<3, true>();
        every_length::<1, true>();
    }

    #[cfg(all(target_pointer_width = "64", target_endian = "little"))]
    #[test]
    fn pack_le_every_length() {
        let src = [1_u8, 2, 3, 4, 5, 6, 7];
        for len in 0..=7 {
            let expected = src[..len]
                .iter()
                .rev()
                .fold(0_usize, |acc, &b| (acc << 8) | usize::from(b));
            // SAFETY: `len <= 7` bytes of `src`
            assert_eq!(unsafe { pack_le(src.as_ptr(), len) }, expected, "{len}");
        }
    }

    /// Tag of high layouts, in the coordinates of a full word.
    const HIGH_TAG: usize = 0b11 << (usize::BITS - 2);

    #[test]
    fn tags() {
        // low: bit 0 of the first word set; high: top two bits of the last
        // word set (what the reprs rely on)
        const BE: bool = cfg!(target_endian = "big");
        const LOW_WORD: usize = if BE { 2 } else { 0 };
        const HIGH_WORD: usize = if BE { 0 } else { 1 };
        let b = Basic::from_slice_copy(b"ab");
        assert_eq!(b.0[LOW_WORD] & 1, 1);
        let s = Small::from_slice_copy(b"ab");
        assert_eq!(s.0[HIGH_WORD] & HIGH_TAG, HIGH_TAG);
        assert_eq!(Tiny::new().0[0], 1, "empty low buffer: only the tag");
    }

    #[test]
    fn const_copy() {
        const B: Basic = Basic::from_slice_copy(b"0123456789");
        assert_eq!(B.as_slice(), b"0123456789");
    }

    #[test]
    fn empty_tag_byte_matches_layout() {
        let basic = Basic::new();
        let small = Small::new();
        let tiny = Tiny::new();
        // Read the raw length byte at the layout-defined offset; this stays
        // meaningful on big-endian targets too.
        // SAFETY: the offset is within the value, which is initialized
        unsafe {
            assert_eq!(
                *(&raw const basic).cast::<u8>().add(Basic::LEN_OFFSET),
                Basic::tag(0)
            );
            assert_eq!(
                *(&raw const small).cast::<u8>().add(Small::LEN_OFFSET),
                Small::tag(0)
            );
            assert_eq!(
                *(&raw const tiny).cast::<u8>().add(Tiny::LEN_OFFSET),
                Tiny::tag(0)
            );
        }
    }
}
