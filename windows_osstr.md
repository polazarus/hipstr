# OS strings on Windows (and UEFI)

hipstr's OS-string families (`HipOsStr`, `HipPath` and their small and tiny
variants) store the bytes of `OsStr::as_encoded_bytes`. This page explains how
hipstr builds and joins them on Windows while staying within std's documented
contract, and where it relies on std's actual encoding, WTF-8.

std also uses WTF-8 on UEFI (its `sys::os_str` selects it for
`any(target_os = "windows", target_os = "uefi")`), so everything here
applies there too: the joiner is compiled for the same two targets, and CI
checks the UEFI build. The Windows tests below do not run on UEFI.

The [std documentation][ffi] is the only contract: [The Rust
Reference][reference] covers the language, not library types such as `OsStr`.

## The contract

[`OsStr::from_encoded_bytes_unchecked`][from-encoded] and its
[`OsString` twin][from-encoded-owned] require bytes that "originated as a
mixture of validated UTF-8 and bytes from `OsStr::as_encoded_bytes` from
within the same Rust version built for the same target platform". The bytes
"can be split either immediately before or immediately after any valid
non-empty UTF-8 substring". std calls the encoding "an unspecified,
platform-specific, self-synchronizing superset of UTF-8".

## Conversions from bytes

The safe conversions from bytes to an OS string (`TryFrom<HipBytes>`,
`try_convert`, `try_to_converted`, and the same from `bstr` and `cstr`) accept
**valid UTF-8 only** off Unix and WASI, Windows included, and fail with
`Utf8Error`. Validated UTF-8 is within the contract whatever the encoding, so
the bytes are adopted without copying and without assuming anything.

OS strings with lone surrogates still convert to bytes, but the safe way back
rejects them. Bytes known to come from an OS string are adopted as they are
with the unsafe `HipOsStr::from_encoded_unchecked`, whose safety contract is
std's. (A `HipPath` is then one infallible conversion away.)

## Joining two OS strings

Appending `tail` to `head` (`push`, `Extend`, `FromIterator`,
`InlineOsStr::try_push`) must give what `OsString::push` gives: a high
surrogate ending `head` and a low surrogate starting `tail` become one
supplementary character. With std's encoding, WTF-8, that means replacing
the two three-byte surrogates (`ED A0..AF xx`, `ED B0..BF xx`) by the
four-byte UTF-8 character.

`wtf8::junction` (in `src/os_string/wtf8.rs`) has three paths:

1. **ASCII.** If the last byte of `head` and the first byte of `tail` are
   ASCII (or there are none), the bytes are concatenated. This check is
   inlined into the callers: two byte comparisons.
2. **Characters and WTF-8 surrogates.** Otherwise the last sequence of
   `head` and the first of `tail` (at most four bytes each) are classified
   by the UTF-8 byte ranges. Whole, valid characters are concatenated: a
   UTF-8 character never combines with its neighbors. A WTF-8 high
   surrogate followed by a low one is replaced by the four-byte character; any
   other mix with WTF-8 surrogates is concatenated. No allocation.
3. **Anything else** is left to std. That never happens with std's WTF-8,
   but would with a future encoding, such as [OMG-WTF-8][omgwtf8] ([RFC
   2295][rfc-2295], accepted in 2018, [not implemented][rfc-2295-tracking]),
   where a borrowed slice may end or start with half of a four-byte
   character. hipstr takes the bytes of `head` after its last valid UTF-8
   character and the bytes of `tail` before its first one, joins only those
   with `OsString::push` in a throwaway buffer, and puts the result back
   between the two. The allocation is the size of the invalid edges, not of
   the strings.

Paths 1 and 3, and the character case of path 2, rely only on the
contract: every cut is next to a valid UTF-8 character or at an end, which
std allows "immediately before or immediately after any valid non-empty
UTF-8 substring", whatever the encoding. The surrogate case of path 2
relies on std's WTF-8: it recognizes the surrogates by their bytes. The
Windows test below fails if that ever changes.

How to join the split halves of OMG-WTF-8 is not specified: the RFC only
requires owned strings to be well-formed WTF-8. Leaving those to std means
hipstr does not have to guess.

Other paths need nothing special: values from `OsStr`, `str` and their owned
forms come from std or are UTF-8; `HipPath::push`, `set_file_name`,
`set_extension` and `add_extension` are done by std's `PathBuf`; `HipPath::pop`
truncates where `Path::parent` ends.

## Tests

- **Against std** (Windows CI, `windows_push_matches_std` in
  `src/convert.rs`): over every short sequence of ASCII, lone and paired
  surrogates, every split pushed with `HipOsStr`, `SmallOsStr` and
  `InlineOsStr` gives the bytes of `OsString::push`. If std's encoding
  changed, this would fail before a release.
- **Every platform** (`src/os_string/wtf8/tests.rs`): every pair of short
  UTF-16 sequences in WTF-8 joins to the WTF-8 of their concatenation; every
  supplementary character joins from its two WTF-8 surrogates; the UTF-8
  classification agrees with `core::str::from_utf8` on every sequence of up
  to three bytes; split halves and malformed edges go to std, with windows
  that stop at the nearest valid UTF-8 characters.
- **The std path, artificially** (Unix, where any bytes are an OS string):
  `push` on `HipOsStr`, `SmallOsStr`, the `HipMut` guard and
  `InlineOsStr::try_push`, with a join that marks the windows, puts std's
  result at the right place, and the inline capacity is checked on the
  result. std's WTF-8 never takes that path, so it cannot be tested against
  std itself.

## References

- std: [`std::ffi` conversions][ffi],
  [`OsStr::from_encoded_bytes_unchecked`][from-encoded],
  [`OsString::from_encoded_bytes_unchecked`][from-encoded-owned],
  [`OsStr::as_encoded_bytes`][as-encoded].
- [WTF-8 encoding][wtf-8]; std's implementation at the MSRV (1.100.0):
  [`core::wtf8`][core-wtf8] and [`sys::os_str::wtf8`][std-wtf8].
- [RFC 2295][rfc-2295] (OMG-WTF-8, [tracking issue][rfc-2295-tracking]) and
  its reference implementation, the [`omgwtf8`][omgwtf8] crate.
- [The Rust Reference][reference]: no mention of OS strings or their encoding.

[wtf-8]: https://wtf-8.codeberg.page/
[reference]: https://doc.rust-lang.org/reference/
[rfc-2295]: https://rust-lang.github.io/rfcs/2295-os-str-pattern.html
[rfc-2295-tracking]: https://github.com/rust-lang/rust/issues/49802
[omgwtf8]: https://github.com/kennytm/omgwtf8
[ffi]: https://doc.rust-lang.org/std/ffi/index.html#conversions
[from-encoded]: https://doc.rust-lang.org/std/ffi/struct.OsStr.html#method.from_encoded_bytes_unchecked
[from-encoded-owned]: https://doc.rust-lang.org/std/ffi/struct.OsString.html#method.from_encoded_bytes_unchecked
[as-encoded]: https://doc.rust-lang.org/std/ffi/struct.OsStr.html#method.as_encoded_bytes
[core-wtf8]: https://github.com/rust-lang/rust/blob/1.100.0/library/core/src/wtf8.rs
[std-wtf8]: https://github.com/rust-lang/rust/blob/1.100.0/library/std/src/sys/os_str/wtf8.rs
