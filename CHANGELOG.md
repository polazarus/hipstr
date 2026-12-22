# Changelog

Notable changes only.

## [Unreleased]

## [0.10.0] - 2026-12-22

Changes since 0.9.2 (the pre-releases 0.10.0-alpha.1 to 0.10.0-rc.1, rolled
into one list). The breaking changes are listed in MIGRATION.md with their
replacements.

### Changed

- **breaking**: `mutate()` returns `HipMut`, a guard that edits the value in
  place instead of round-tripping through the std owned type. It makes the
  value unique once (copying a borrowed or shared value to a thin buffer),
  caches the storage's start, length and capacity like a `Vec`, and on drop
  writes the length back and moves a short heap value inline; `truncate` and
  `clear` keep the capacity while it lives. A leaked guard leaves an empty
  value. `RefMut` is gone, and so is `HipCStr::mutate`. Building a 4096-char
  string with `mutate().push` is 7–9× faster than `push` on the value, and
  faster than `String::push`.
- `HipMut` has the mutating API of its family, shared with the value's own
  methods: the `Vec<u8>` operations for bytes and `HipBStr` (`insert`,
  `remove`, `retain`, `dedup*`, `resize*`, `split_off`, `spare_capacity_mut`,
  `set_len`, `drain`, `splice`, `extract_if`, `append`, …), the `String`
  ones for strings (`insert_str`, `replace_range`, `retain`, `drain`, …),
  `push` and ASCII case for OS strings, and the path edits. Prefer it for
  several edits in a row; for a single edit, the value's own method is as
  fast or faster. Its iterators are `DrainMut`, `SpliceMut` and
  `ExtractIfMut` (in `hipstr::bytes` and `hipstr::bstr`) and `DrainMut` (in
  `hipstr::str`).
- **breaking**: three renames for consistency: the `Utf8` encoding is
  `enc::Str`, the byte-string aliases end in `Bytes` (`HipByt` → `HipBytes`,
  `SmallByt` → `SmallBytes`, `TinyByt` → `TinyBytes`, their `Local*`
  variants, and `InlineByt` → `InlineBytes`), and the `string` module is
  `str`, so the backend-generic aliases are `hipstr::str::HipStr<'a, B>`.
- **breaking**: the inherent consuming conversions that duplicate
  `From`/`TryFrom` are removed: `into_string`, `into_str`, `into_vec`,
  `into_bytes`, `into_bstring`, `into_c_string`, `into_os_string`,
  `into_path_buf`, `into_os_str` and the `into_boxed_*` methods. Use the
  `From`/`TryFrom` impls (`String::from`/`try_from`, `Vec::from`,
  `HipBytes::from`, `Box::from`, …); `HipCStr::into_bytes_with_nul` remains.
  Const input constructors (`borrowed`, `from_static`, `from_utf8`,
  `inline`, …) are unchanged.
- **breaking**: errors of consuming conversions keep the value, as
  `ConvertError`: `FromUtf8Error` is an alias for
  `ConvertError<HipBytes, Utf8Error>` (keeping `as_bytes`, `into_bytes` and
  `utf8_error`); `TryFrom<HipBytes>` and `TryFrom<HipCStr>` for `String`
  return `ConvertError<Source, Utf8Error>` instead of `Utf8Error` and
  `IntoStringError`; `HipCStr::from_bytes_with_nul` returns `ConvertError`;
  `SliceError` has `as_source` (not `source`) and implements `Eq`. The error
  types are re-exported from the crate root and `convert` (slice errors also
  from `bytes`, `str` and `bstr`).
- **breaking**: `OsStrError` is removed: the safe conversions from bytes to
  OS strings and paths (`TryFrom<HipBytes>`, `try_convert`, from `bstr` and
  `cstr` too) fail with `Utf8Error` where they need UTF-8 (every platform but
  Unix and WASI, as before). Bytes from an OS string that are not UTF-8 (on
  Windows, lone surrogates) are adopted with the unsafe
  `HipOsStr::from_encoded_unchecked`.
- **breaking**: `HipBStr::from_static` takes a `&'static [u8]` byte literal
  (and is `const`); use `HipBStr::borrowed(&BStr)` for a `BStr` slice.
- **breaking**: the `pattern` traits (`Pattern`, `ReversePattern`,
  `DoubleEndedPattern`) are sealed: their pieces are adopted as slices
  without checks, which only the crate's patterns can guarantee (a custom
  pattern returning a foreign piece panicked). `pattern::Adopt` is internal.
  `Pattern::MatchIndices` is `Iterator<Item = (usize, &'a str)>`.
- **breaking**: `replace` and `replacen` are inherent on strings, so a call
  that resolved through `Deref` to `str`'s and produced a `String` produces
  a `HipStr` instead (an annotated `String` binding needs `.into()`).
- **breaking**: internals are sealed: the representation types `Wide`,
  `Small` and `Tiny` are public, but `Repr` is crate-internal (and no longer
  re-exported at the root, nor is `Inline`: use `hipstr::inline::Inline`; the
  root `Inline*` aliases are unchanged); the backend internals
  (`BackendImpl`, `Counter`, `CounterOps`, `InitPrefix`, `UpdateResult`, the
  counter types) are crate-private, with `Arc`, `Rc` and `Unique` as opaque
  markers and `Backend` sealed; `ByteVec` is an opaque sealed bound.
- **breaking**: cross-family inherent methods are gated on the target
  family's feature.
- `append` on byte strings (the value's and the guard's) takes any byte
  vector: a `Vec<u8>`, a byte value of any size, backend or byte encoding,
  or a guard. Into an empty value, a long source has its buffer moved rather
  than copied whenever the target can hold it (4–15× faster than copying,
  and faster than `Vec::append`). A borrowed source is now copied, where
  `append(&mut Self)` used to swap it in for free.
- path editing happens in place on Unix (`push`, `extend`, `set_file_name`,
  `set_extension`, `add_extension`) instead of going through a `PathBuf`:
  repeated edits are no longer quadratic for the 2- and 1-word types (`push`
  is ~9× faster for 200 components).
- Windows: `push` on OS strings (`HipOsStr`, `SmallOsStr`, `TinyOsStr`,
  `InlineOsStr::try_push`, and `Extend`/`FromIterator`) joins WTF-8
  surrogate pairs without allocating, as before, but faster; any other edge
  (none with std's WTF-8, but for instance RFC 2295's OMG-WTF-8 split
  halves) is joined by `OsString::push`, on the bytes around the junction
  only, instead of being concatenated.
- an adopted vector (`From<String>`, `From<Vec<u8>>`, …) that has to grow is
  moved to a thin buffer rather than grown as a `Vec`.
- `HipBStr::make_ascii_lowercase`/`make_ascii_uppercase` leave a borrowed or
  shared value as it is when no byte changes, like `HipBytes`'s.
- `pop_if` checks the last byte on a local copy: accepted bytes and
  unchanged rejections avoid a copy-on-write copy, and a rejected mutation
  copies only when the value is borrowed or shared.
- **performance**:
  - faster construction and cleanup across all representations and
    families (inline copies, heap slice allocation, drop and unique-owner
    release); borrowed/static construction, clone, access and equality are
    unchanged;
  - clones of thread-safe values increment the count like std's `Arc` (a
    clone+drop was up to ~30% slower on one thread, ~50% with 4);
  - `push` writes in place when the value is inline or uniquely owned (4096
    one-byte pushes into reserved room: 9.7 → ~2.8 ns per byte);
    `HipStr::push` of an ASCII character is up to 2× faster;
  - bulk edits: `extend` appends iterators of 8 bytes or more in one copy
    (~120× faster for 64 KiB), and `retain`, `retain_mut`, `dedup_by*` and
    `str::retain` compact through pointers (`retain` of 1 MiB at `Vec`'s
    speed); `extend` of a large iterator leaves the value unchanged if the
    iterator panics;
  - `splice` no longer allocates for replacements up to 64 bytes;
  - strings the library builds are written in place: `from_utf16*`
    (1.4–2×), `replace`/`replacen` (up to 2× on short strings), and ASCII
    `to_lowercase`/`to_uppercase` (1.1–2.7×);
  - `From<Hip> for Vec` of a Wide view inside a uniquely owned adopted
    vector reuses the vector instead of copying; `TryFrom<HipBytes> for
    String` checks the UTF-8 before taking the vector; `From<HipBStr>` for
    `Arc<[u8]>` and `Rc<[u8]>` copies once, not twice.

### Added

- `HipStr::replace` and `HipStr::replacen` (and on `SmallStr` and
  `TinyStr`), taking the crate's patterns; `[char; N]` and `&[char; N]`
  patterns support reverse and double-ended search.
- `HipOsStr::from_encoded_unchecked` (unsafe, `const`): adopts a `HipBytes`
  as an OS string as it is (no check, no copy; the representation is kept).
- `ConvertError::into_reason` and `ConvertError::map_reason`.
- `HipPath::to_string_lossy` and `HipPath::to_str`, borrowing the path when
  it is valid UTF-8; `HipOsStr::to_ascii_lowercase`/`to_ascii_uppercase`
  returning a `HipOsStr`; `HipBStr::to_ascii_lowercase`/`to_ascii_uppercase`
  returning a `HipBStr`, and the in-place `make_ascii_*`.
- conversions to std types that were missing: `From<HipStr>` for
  `Box<[u8]>` and `PathBuf`, `From<HipOsStr>` for `PathBuf`,
  `TryFrom<HipBytes>`, `TryFrom<HipCStr>` and `TryFrom<HipBStr>` for
  `String`, `From<HipBStr>` for `Box<[u8]>`, `Arc<[u8]>` and `Rc<[u8]>`,
  reference conversions for the OS string and path families, `&mut [u8]`
  comparisons, and the remaining inline trait impls.
- `os_string::windows` documentation page: how OS strings are converted and
  joined on Windows and UEFI, and the tests comparing it with std.

### Fixed

- UEFI: `push` on OS strings joins a WTF-8 surrogate pair split across the
  two strings, as on Windows (std uses WTF-8 there too); it concatenated
  them into a non-canonical six-byte sequence.
- no-atomics targets (such as `thumbv6m-none-eabi`) build: the conversions
  and trait impls using `alloc::sync::Arc` are gated on pointer-width
  atomics.
- `serde` support for OS strings and paths compiles on `std` targets other
  than Unix and Windows (it is gated where serde's own `OsStr` impls exist).
- `set_extension`/`add_extension` validate the extension before looking for
  a file name, like `PathBuf` (a separator in the extension of a path
  without a file name returned `false` instead of panicking).
- every public item is documented, including the `pattern` traits.

## [0.9.2] - 2026-12-20

### Fixed

- `InlineOsStr::try_push` on Windows could build ill-formed WTF-8 from a
  UTF-16 surrogate pair split across the value and the pushed OS string; the
  pair is now joined, like `OsString::push` and `HipOsStr::push`. A
  Windows-only regression test covers the joined result and the capacity
  check.

## [0.9.1] - 2026-12-16

### Fixed

- converting a shared heap value (`Wide` or `Small`) to the 1-word `Tiny`
  representation no longer writes `header.len` on a shared buffer; only a
  unique view shorter than its buffer updates the header. The old in-place
  write was a data race under the `Arc` backend.
- added regression tests and a shared-conversion matrix covering every size,
  backend and family (backport of the 0.10.0-alpha.4 tests).

## [0.9.0] - 2026-11-28

A rewrite of the crate around one generic type, `Hip<E, R>` (encoding ×
representation), with the old names kept as aliases. See
[MIGRATION.md](MIGRATION.md).

### Added

- comparisons generated from one table per family (`==` and `<`, both
  directions): inline values compare with the same std types as `Hip` values
  (arrays, `Box`, `Cow`, …); `Hip` and inline values order against each
  other; strings with OS strings, OS strings with paths, and `bstr` byte
  strings with bytes and strings, across `Hip` and inline values
- systematic conversions (`hipstr::convert`): `Hip::convert`/`try_convert`
  (and `to_converted`/`try_to_converted`) change the family, the
  representation and the backend at once, keeping the buffer whenever the
  target can hold it (a uniquely owned buffer changes backend in place);
  generated `From`/`TryFrom` impls between every pair of families and of
  representations, by value and by reference; `ConvertError` gives the value
  back on failure
- `From<&Owned>`, `From<&mut Slice>`, `From<Rc<Slice>>` and `From<Arc<Slice>>`
  for every family
- inline values: `const` `try_resize` and `widen`, `convert`/`try_convert`
  between families; `const` `Hip::try_to_inline`, `Hip::from_inline` and
  `Hip::try_from_inline`, and `TryFrom<Hip>` by value
- one Cargo feature per representation (`hip`, `small`, `tiny`) and per
  family (`bytes`, `str`, `cstr`, `osstr`, `path`, and the existing `bstr`),
  all enabled by default except `bstr`
- 2-word (`SmallStr`, `SmallBytes`, …) and 1-word (`TinyStr`, `TinyBytes`, …)
  types for every family, beside the 3-word `HipStr`, `HipBytes`, …
- fixed-capacity inline types: `InlineStr`, `InlineBytes`, `InlineCStr`,
  `InlineBStr`, `InlineOsStr`, `InlinePath` (`inline::InlineStr<N>` for any
  capacity up to 254 bytes): `Copy`, never allocating, with a `const` API
  (construction, accessors, `push`, `push_str`, `pop`, `insert`, `remove`,
  `truncate`, …) and `try_` versions returning `CapacityError`
- C strings: `HipCStr`, `SmallCStr`, `TinyCStr` (`no_std`), dereferencing to
  `CStr` without copy
- `bstr` byte strings: `HipBStr`, `SmallBStr`, `TinyBStr` (`bstr` feature),
  dereferencing to `bstr::BStr`
- std method parity: the `Vec<u8>` API on byte strings (`insert`, `remove`,
  `drain`, `splice`, `extract_if`, `retain`, `dedup`, `resize`, `split_off`,
  `append`, …), the `String` API on strings (`insert_str`, `replace_range`,
  `retain`, `drain`, `split_off`, `from_utf16le`, …), `try_reserve`,
  `reserve_exact`, `into_boxed_*`, `leak`, and the `CString`, `OsString`,
  `PathBuf` methods (`push`/`pop`/`set_extension` on paths, …)
- std trait parity: `DerefMut`/`AsMut`/`BorrowMut` (copy-on-write) for bytes,
  strings and `BStr`; `Add`/`AddAssign<&str>`; owning and borrowing
  `IntoIterator`; `io::Write`; more `Extend`/`FromIterator`/`From`/`TryFrom`;
  `From<_>` for `Box`/`Rc`/`Arc` slices
- faster inline construction: values are built word by word in registers
  (2–4× faster than the first rewrite, on par with 0.8 for 3 words and faster
  for 2 and 1 word)
- `const` accessors (`len`, `is_empty`, `as_ptr`, `as_str`, `as_slice`, …) on
  every type
- `compat/LEDGER.md`: every stable std method and its status, checked in CI
- differential tests against `Vec<u8>` and `String`

### Changed

- **breaking**: the `unstable` feature, without effect since the backend trait
  was sealed, is removed
- **breaking**: `into_vec`, `into_string`, `into_os_string`, `into_path_buf`
  are infallible (O(1) when the value uniquely owns an adopted buffer)
- **breaking**: `HipOsStr::to_str` returns `Option<&str>` like std (the sharing
  conversion is `into_str`)
- **breaking**: `capacity()` of a shared value is its length; heap capacities
  may be rounded up
- **breaking**: with the `bstr` feature, `HipBytes` no longer dereferences to
  `BStr` (feature-dependent `Deref` was not additive): use `HipBStr`, or
  `AsRef<BStr>`
- **breaking**: public modules `vecs`, `smart`, `common` and the deprecated
  `Local`/`ThreadSafe` backend aliases removed; new public modules `bstr`,
  `cstr`, `enc`, `hip` (`Repr` is re-exported at the crate root)
- MSRV 1.100, edition 2024; no more exposed provenance (Miri strict
  provenance clean)
- the 2- and 1-word types keep only their own (thin) buffers: their heap
  reads are a pointer and a length (no header load nor kind check), and
  `From<String>`/`From<Vec<u8>>`/`into_string`/`into_vec` copy for them (the
  3-word types still adopt buffers)
- `shrink_to`/`shrink_to_fit` shrink uniquely owned buffers in place
  (`realloc`) and leave shared ones alone, unless the value shows only part
  of the buffer (then copied, so that the rest can be freed)
- `split_off` on 3-word values shares the buffer (O(1)) instead of copying
  the tail
- `into_vec` (and the other `into_*`) copy only the visible bytes of a
  shortened or shared value
- `extract_if` and `String`-style `retain` unshare the value once, not per
  element

### Fixed

- the docs.rs build: it failed since Rust 1.92 removed the `doc_auto_cfg`
  feature (0.8.1 has no docs on docs.rs)
- loom is an optional dependency (`loom` feature, testing only): it no
  longer appears in the lock files of dependent crates (#52)
- paths compared with `Box<OsStr>` compared bytes instead of paths
- `HipStr: Borrow<BStr>` and `HipPath: Borrow<OsStr>` violated `Borrow`'s
  contract (different hashes): removed
- borsh deserialization pre-allocated the untrusted length prefix
- `HipOsStr::push` (and `Extend`/`FromIterator` of OS strings) on Windows
  could build ill-formed WTF-8 from a surrogate pair split across the two
  strings: the pair is now joined, like `OsString::push`
- `reserve_exact`/`try_reserve_exact` grew geometrically

## [0.8.2] - 2026-11-28

### Fixed

- the docs.rs build, which failed since Rust 1.92 removed the `doc_auto_cfg`
  feature (0.8.1 has no docs on docs.rs)

## [0.8.1] - 2026-11-28

### Fixed

- **soundness**: values with the thread-local `Local` (`Rc`) backend were
  `Send`, so a clone sent to another thread could race on the reference
  count (undefined behavior). They are no longer `Send`; use the default
  thread-safe types to share across threads. Reported and fixed by
  Ollie-Pearce in [#54](https://github.com/polazarus/hipstr/pull/54).

## [0.8.0] - 2025-02-10

### Added

- add `as_ptr` to strings.
- add `as_mut_ptr` and `as_mut_ptr_unchecked` to strings and bytes

### Changed

- improve feature testing in CI
- improve doc
- update some dev dependencies

### Fixed

- remove accidentally mandatory dependency to `serde`
- fix `bstr` feature in `no_std`
- fix some clippy lints

## [0.7.1] - 2026-12-03

### Fixed

- **soundness**: values with the thread-local `Local` (`Rc`) backend were
  `Send`, so a clone sent to another thread could race on the reference
  count (undefined behavior). They are no longer `Send`; use the default
  thread-safe types to share across threads. Reported and fixed by
  Ollie-Pearce in [#54](https://github.com/polazarus/hipstr/pull/54).
- the docs.rs build, which fails since Rust 1.92 removed the `doc_auto_cfg`
  feature

## [0.7.0] - 2025-01-10

### Added

- add new unique (non-shared) strings and byte vectors
- add `as_borrowed`
- add inline `const` constructors
- add opt-in borsh serialization support for bytes and strings
- add new comparisons with `bstr` types
- add some missing comparisons

### Changed

- refactor the backend to support unique references
- remove low-level `Raw` type
- improve deserialization for strings, bytes and paths, see [#38](https://github.com/polazarus/hipstr/pull/38) and follow-up work
- bump minimum supported Rust version (msrv) to 1.84

### Removed

- remove `serde_bytes` dependency
- remove `sptr` dependency (following provenance API stabilization in Rust 1.84)

### Fixed

- compilation with `serde` for non-Windows non-Unix targets, in particular wasm

## [0.6.1] - 2026-12-03

### Fixed

- **soundness**: values with the thread-local `Local` (`Rc`) backend were
  `Send`, so a clone sent to another thread could race on the reference
  count (undefined behavior). They are no longer `Send`; use the default
  thread-safe types to share across threads. Reported and fixed by
  Ollie-Pearce in [#54](https://github.com/polazarus/hipstr/pull/54).

## [0.6.0] - 2024-10-08

### Changed

- implement `core::error:Error` for custom errors, rather than
  `std::error::Error` and bump msrv

### Fixed

- fix doc issue [#28](https://github.com/polazarus/hipstr/issues/28)
- fix MIRI check due to provenance loss
  [#32](https://github.com/polazarus/hipstr/pull/32)

- fix some new clippy lints (and some future lints)

## [0.5.2] - 2026-12-03

### Fixed

- **soundness**: values with the thread-local `Local` (`Rc`) backend were
  `Send`, so a clone sent to another thread could race on the reference
  count (undefined behavior). They are no longer `Send`; use the default
  thread-safe types to share across threads. Reported and fixed by
  Ollie-Pearce in [#54](https://github.com/polazarus/hipstr/pull/54).

## [0.5.1] - 2024-08-02

### Added

- add optional `bstr` crate support
- add `truncate`, `pop`, and `clear`
- add `concat` and `join`
- add `with_capacity`
- add `shrink_to_fit` and `shrink`

### Fixed

- some clippy lints
- fix truncating `set_len` on borrowed
- fix truncating `set_len` on allocated

## [0.5.0] - 2024-06-24

### Added

- new conversion to `Cow`s
- a niche to make `Option<HipStr>` the same size as `HipStr`

### Changed

- update MSRV to 1.77
- backend complete overall with its own custom RC implementation

### Fixed

- fixed some clippy lints

## [0.4.0] - 2023-12-01

### Added

- add `HipPath` and `HipOsStr` (#11)
- more methods to keep working with `Hip*` types when possible (#13)
- add pattern methods on `HipStr` (#17)
- more comparisons (#15)

Most of those addition are breaking because they shadows `str`'s methods.

### Changed

- make equality more efficient (#12 then #18)
- better coverage with more tests (#14)

## [0.3.3] - 2023-10-30

### Fixed

- fix clippy lint in `bytes/cmp.rs`
- fix missing `std::error::Error` impl for `string::SliceError`

## [0.3.2] - 2023-08-18

### Added

- Add trait impls for OsStr/Path compatibility
- Add push_str and push
- Add performance chart generation

## [0.3.1] - 2023-08-14

### Changed

- Improve overall performances
- Add more state of the art in the README

## [0.3.0] - 2023-08-12

### Added

- Add support for Copy On Write for any lifetime (like `std::borrow::Cow`)
- Add opt-in `borrow_deserialize`
- More tests

### Changed

- Normalize representation of short allocated string to inlined string

### Removed

- On-demand inlining with `inline`

## [0.2.0] - 2023-07-06

### Fixed

- Fix bad assert when taking full slice

### Added

- Add mutable accessor (may clone data) `to_mut_slice` for `HipBytes`,
  `to_mut_str` for `HipStr`
- Add forced inlining (`inline` method)
- More docs
- More CI
- Set MSRV

### Changed

- Lower `serde` version requirement

## [0.1.0] - 2023-06-01

Initial release

<!-- [unreleased]: https://github.com/polazarus/hipstr/compare/0.10.0...HEAD -->

[Unreleased]: https://github.com/polazarus/hipstr/compare/0.10.0...HEAD
[0.10.0]: https://github.com/polazarus/hipstr/compare/0.9.0...0.10.0
[0.9.2]: https://github.com/polazarus/hipstr/compare/0.9.1...0.9.2
[0.9.1]: https://github.com/polazarus/hipstr/compare/0.9.0...0.9.1
[0.9.0]: https://github.com/polazarus/hipstr/compare/0.8.1...0.9.0
[0.8.2]: https://github.com/polazarus/hipstr/compare/0.8.1...0.8.2
[0.8.1]: https://github.com/polazarus/hipstr/compare/0.8.0...0.8.1
[0.8.0]: https://github.com/polazarus/hipstr/compare/0.7.0...0.8.0
[0.7.1]: https://github.com/polazarus/hipstr/compare/0.7.0...0.7.1
[0.7.0]: https://github.com/polazarus/hipstr/compare/0.6.0...0.7.0
[0.6.1]: https://github.com/polazarus/hipstr/compare/0.6.0...0.6.1
[0.6.0]: https://github.com/polazarus/hipstr/compare/0.5.1...0.6.0
[0.5.2]: https://github.com/polazarus/hipstr/compare/0.5.1...0.5.2
[0.5.1]: https://github.com/polazarus/hipstr/compare/0.5.0...0.5.1
[0.5.0]: https://github.com/polazarus/hipstr/compare/0.4.0...0.5.0
[0.4.0]: https://github.com/polazarus/hipstr/compare/0.3.3...0.4.0
[0.3.3]: https://github.com/polazarus/hipstr/compare/0.3.2...0.3.3
[0.3.2]: https://github.com/polazarus/hipstr/compare/0.3.1...0.3.2
[0.3.1]: https://github.com/polazarus/hipstr/compare/0.3.0...0.3.1
[0.3.0]: https://github.com/polazarus/hipstr/compare/0.2.0...0.3.0
[0.2.0]: https://github.com/polazarus/hipstr/compare/0.1.0...0.2.0
[0.1.0]: https://github.com/polazarus/hipstr/releases/tag/0.1.0
