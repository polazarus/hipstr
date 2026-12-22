# Changelog

Notable changes only.

## [Unreleased]

## [0.10.0-rc.1] - 2026-12-22

First release candidate of 0.10, after 0.10.0-alpha.7.

### Added

- `HipOsStr::from_encoded_unchecked` (unsafe, `const`): adopts a `HipBytes`
  as an OS string as it is (no check, no copy; borrowed, inline or shared
  stays so). Like std, there is no path version: convert the result into a
  `HipPath`, which keeps the representation too.
- `os_string::windows` documentation page: how OS strings are converted
  (within std's documented contract) and joined (relying on std's WTF-8) on
  Windows and UEFI, and the tests that compare it with std.

### Changed

- Windows: `push` on OS strings (`HipOsStr`, `SmallOsStr`, `TinyOsStr`,
  `InlineOsStr::try_push`, and `Extend`/`FromIterator`) concatenates valid
  UTF-8 edges and joins WTF-8 surrogate pairs without allocating, as before,
  but faster: an inlined ASCII check, and a UTF-8 classification of the
  edges without `from_utf8`. Any other edge (none with std's WTF-8, but for
  instance RFC 2295's OMG-WTF-8 split halves) is now joined by
  `OsString::push`, on the bytes around the junction only, instead of being
  concatenated.
- **breaking**: the safe conversions from bytes to OS strings and paths
  (`TryFrom<HipBytes>`, `try_convert`, from `bstr` and `cstr` too) accept
  only valid UTF-8 on Windows, as on other non-Unix platforms, and fail with
  `Utf8Error`; `OsStrError` is removed. Validated UTF-8 is within std's
  documented contract, where well-formed WTF-8 relied on std's undocumented
  encoding. Bytes from an OS string, lone surrogates included, are adopted
  with the unsafe `HipOsStr::from_encoded_unchecked`.
- **breaking**: removed the `Repr` and `Inline` crate-root re-exports.
  `Repr` is now crate-internal; use the public `Wide`, `Small` and `Tiny`
  representation types directly. The generic `Inline` type remains available
  at `hipstr::inline::Inline` (the root `Inline*` aliases are unchanged).

### Fixed

- UEFI: `push` on OS strings joins a WTF-8 surrogate pair split across the
  two strings, as on Windows (std uses WTF-8 there too); it concatenated
  them into a non-canonical six-byte sequence.
- `HipPath::set_extension` and `add_extension` reject exactly std's path
  separators of the platform (`std::path::is_separator`): previously `/`
  and `\` on Windows and `/` everywhere else, which was wrong on UEFI and
  SOLID (`\` only) and Cygwin (both).

## [0.10.0-alpha.7] - 2026-12-21

Performance release after 0.10.0-alpha.6: construction and cleanup are faster
across all representations, while borrowed/static construction, clone, access
and equality behavior are unchanged.

### Changed

- **performance**: faster construction and cleanup across the representations
  (`HipStr`, `SmallStr`, `TinyStr`, and the other families): specialized
  little-endian 64-bit inline copy, fixed-size medium heap copies, a single
  exact allocation/header/copy path for heap slices, and streamlined drop and
  unique-owner release paths. Borrowed/static constructors, clone, access and
  equality behavior are unchanged.

## [0.10.0-alpha.6] - 2026-12-21

Follow-up after 0.10.0-alpha.5: const and platform-string input constructors
are clearer, Windows WTF-8 conversion is validated, unwind paths are covered,
CI is shared between main and releases, and the consuming conversion surface
is smaller.

### Added

- `HipBStr::from_static(&'static [u8])` as a `const` constructor for
  byte-string literals, matching `from_static` on the other families.
- clarified `from_static` (the `const` string-literal shorthand) versus
  `borrowed` (the generic `AsRef<OsStr/Path>` constructor, including
  `'static` OS-string/path references) on `HipOsStr` and `HipPath`.

### Fixed

- feature-only builds without a representation feature (for example
  `--no-default-features --features bstr,str`) compile again: the
  `TryFrom<HipBStr/HipCStr/HipOsStr/HipPath>` string conversions check UTF-8
  and move the representation directly instead of using `Hip::try_convert`,
  which requires a size feature; `From<HipStr> for Box<[u8]>` no longer
  requires the cross-family conversion either.
- Windows family conversions now accept well-formed WTF-8 instead of only
  UTF-8, so valid OS strings containing lone UTF-16 surrogates round-trip
  through `HipBytes`/`HipPath` safely; paired three-byte surrogate sequences
  remain rejected.
- `HipMut` now restores its cached pointer, length and capacity if a
  `with_hip` operation unwinds, so catching a panic and reusing the guard is
  safe.
- `serde` support for OS strings and paths now compiles on
  non-Unix/non-Windows `std` targets (the OS-string impls are gated where
  serde's own `OsStr` impls exist).
- updated documentation for copy wording, representation/feature contracts
  and `ExtractIf` leak behaviour.

### Changed

- **breaking**: removed the inherent consuming conversion methods that
  duplicate `From`/`TryFrom`: `into_str` on `HipBStr`, `HipCStr`, `HipOsStr`
  and `HipPath`; `into_vec` on `HipBytes`; `into_bytes` on `HipStr`,
  `HipBStr`, `HipCStr` and `HipOsStr`; `into_bstring`/`into_c_string`/
  `into_os_string`/`into_path_buf`; `into_os_str` on `HipPath`; and the
  `into_boxed_slice`/`into_boxed_str`/`into_boxed_c_str`/`into_boxed_os_str`/
  `into_boxed_path` methods. Use the corresponding `From`/`TryFrom` impls
  (`Vec::from`, `String::from`/`try_from`, `HipBytes::from`, etc.);
  `HipCStr::into_bytes_with_nul` remains because keeping the NUL has no
  `From` equivalent. Const input constructors (`borrowed`, `from_static`,
  `from_utf8`, `inline`, …) are unchanged.
- internal cleanup guards use `core::mem::DropGuard` where it is equivalent
  (`HipMut::sync`, `Tiny::with_owner`, and compaction in `retain`/`dedup` and
  `str::retain`, now sharing one guard implementation); regression tests pin
  the panic/unwind and drop paths.
- CI now runs `clippy -D warnings` as a blocking gate for releases (still
  advisory SARIF on ordinary pushes), enables strict Miri provenance, generates
  an ephemeral lockfile for weekly `cargo audit`, runs the no-`hip`
  `feature_replace` combinations, checks wasm compilation, and uses a real
  no-default-features `no_std` check. A shared `verify.yml` reusable workflow
  now backs both main CI and release verification, including std parity,
  feature-powerset, MSRV, no-atomics, wasm, docs.rs and loom checks.

## [0.10.0-alpha.5] - 2026-12-20

API-freeze pass after 0.10.0-alpha.4: internals are sealed behind opaque
markers, feature-gated methods line up with their families, consuming
conversion errors preserve the original `Hip` value, and the Windows
`InlineOsStr::try_push` fix from the review is included (also released in
0.9.2).

### Fixed

- Windows `InlineOsStr::try_push` joins UTF-16 surrogate pairs split across the
  value and the pushed OS string instead of storing ill-formed WTF-8.
- conversions and trait impls using `alloc::sync::Arc` are gated on
  pointer-width atomics, so `thumbv6m-none-eabi` and other no-atomics targets
  build without that backend.
- `FromUtf8Error` documentation builds with restricted feature sets, and the
  `bstr` thread-safety compile-fail doctests only run when that feature is
  enabled (nightly runs default-feature doctests).
- `replace`/`replacen` and `Pattern` no longer require the `hip` feature, and
  `[char; N]` / `&[char; N]` patterns support reverse and double-ended search.
- missing std-parity impls added: `TryFrom<HipCStr> for String`, `From<HipStr>`
  / `From<HipOsStr>` for `PathBuf`, reference conversions for the OS string and
  path families, `&mut [u8]` comparisons, and the remaining inline trait impls.
- documentation corrections across conversion, slicing, parity and feature
  contracts; the std-method ledger is now accompanied by a checked
  `compat/ledger.py --traits` std-trait parity gate and differential tests for
  CStr, OsStr and Path.

### Added

- `ConvertError::into_reason` and `ConvertError::map_reason` for taking or
  transforming the failure reason while keeping the value.
- Windows-only regression test for `InlineOsStr::try_push`, plus exhaustive
  shared-conversion and CStr/OsStr/Path differential coverage.

### Changed

- **breaking**: removed the inherent `into_string` methods from `HipStr`,
  `HipCStr`, `HipOsStr` and `HipPath` in favor of `From`/`TryFrom`:
  `String::from(hip_str)` remains infallible, while `String::try_from` for
  `HipBytes`, `HipCStr`, `HipOsStr`, `HipPath` and `HipBStr` returns
  `ConvertError<Source, Utf8Error>` and preserves the original value on failure.
- **breaking**: `HipBStr::from_static` now takes `&'static [u8]` instead of
  `&'static BStr`; use `HipBStr::borrowed(&BStr)` for `BStr` slices.
- **breaking**: error unification around `ConvertError`. `FromUtf8Error<R>` is
  now a type alias for `ConvertError<HipBytes, Utf8Error>` (keeping the
  `as_bytes`, `into_bytes` and `utf8_error` convenience methods);
  `TryFrom<HipBytes> for String` and `TryFrom<HipCStr> for String` return
  `ConvertError<Source, Utf8Error>` instead of `Utf8Error` and
  `IntoStringError`; and `into_str` on `HipBStr`, `HipCStr`, `HipOsStr` and
  `HipPath` returns `ConvertError<Self, Utf8Error>` instead of
  `Result<_, Self>`. Use `into_source()`/`reason()` (or `as_source()`/`map_reason`)
  to recover the original value and the UTF-8 error. `HipCStr::into_string`
  keeps std's `IntoStringError`, mirroring `CString::into_string`.
- **breaking**: the representation types `Wide`, `Small` and `Tiny` are public,
  while the `Repr` operations moved to a crate-private supertrait (`ReprOps`);
  the public `Repr` trait carries only associated types and constants.
- **breaking**: backend internals (`BackendImpl`, the counter types,
  `InitPrefix`, `UpdateResult`, `Counter`) are crate-private. `Arc`, `Rc` and
  `Unique` are opaque marker types and `Backend` is a sealed marker whose
  counter operations are internal.
- **breaking**: `ByteVec` is an opaque sealed marker bound for `append`; its
  operations (`appended_bytes`, `clear_appended`, `take_repr`) are
  crate-internal.
- **breaking**: cross-family inherent methods are gated on the target family's
  feature; `HipCStr::from_bytes_with_nul` returns `ConvertError`; `SliceError`
  uses `as_source` (not `source`) and implements `Eq`; error types are
  re-exported from the crate root and `convert` (slice errors also from
  `bytes`, `str` and `bstr`).
- `pop_if` checks the last byte on a local copy: accepted bytes and unchanged
  rejections avoid a copy-on-write copy (normalizing a shortened heap value
  inline may still copy), and a rejected mutation copies only when the value
  is borrowed or shared.
- CI covers release branches, no-atomics targets, strict Miri provenance,
  additional loom models and weekly `cargo audit`; release and dependency
  configuration is pinned or removed where unused.

## [0.10.0-alpha.4] - 2026-12-16

Fixes a soundness issue in conversions to the 1-word `Tiny` representation:
converting a shared heap value no longer writes the shared buffer header in
place (a data race when another handle reads it concurrently). No API change.

### Fixed

- converting a shared heap value (`Wide` or `Small`) to `Tiny` no longer
  writes `header.len` on a shared buffer; only a unique view shorter than its
  buffer updates the header. Regression tests and a shared-conversion matrix
  cover every size, backend and family.

## [0.10.0-alpha.3] - 2026-12-01

`mutate()` edits the value in place through a `HipMut` guard, which carries
its family's mutating API (breaking: `RefMut` and `HipCStr::mutate` are gone;
see MIGRATION.md). Byte `append` takes any byte vector and moves its buffer
when it can, and the strings the library builds are written in place.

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
- an adopted vector (`From<String>`, `From<Vec<u8>>`, …) that has to grow is
  moved to a thin buffer rather than grown as a `Vec`: thin buffers are
  preferred whenever the bytes are reallocated anyway.
- `HipMut` has the mutating API of its family, written once and shared with
  the value's own methods (one implementation, two entry points): the
  `Vec<u8>` operations for bytes and `HipBStr` (`insert`, `remove`,
  `retain`, `dedup*`, `resize*`, `split_off`, `spare_capacity_mut`,
  `set_len`, `drain`, `splice`, `extract_if`, `append`, …), the `String` ones for
  strings (`insert_str`, `replace_range`, `retain`, `drain`, …), `push` and
  ASCII case for OS strings, and
  the path edits (in place on Unix). Prefer it for several edits in a row:
  for a single edit, the value's own method is as fast or faster (no guard to
  enter and leave, and a shrinking edit of a borrowed or shared value stays
  O(1)).
- `HipStr::push` (and the other string sizes) appends an ASCII character
  through the representation's fused fast path: up to 2× faster.
- `HipBStr::make_ascii_lowercase`/`make_ascii_uppercase` leave a borrowed or
  shared value as it is when no byte changes, like `HipBytes`'s.
- the guard's iterators are `DrainMut`, `SpliceMut` and `ExtractIfMut` (in
  `hipstr::bytes` and `hipstr::bstr`) and `DrainMut` (in `hipstr::str`).
  They share their implementation with the value's `Drain`, `Splice` and
  `ExtractIf`, whose behaviour is unchanged; those now implement
  `AsRef<[u8]>` on byte strings, like `vec::Drain`.
- `append` on byte strings (the value's and the guard's) takes any byte
  vector: a `Vec<u8>`, a byte value of any size, backend or byte encoding,
  or a guard (the sealed `ByteVec` trait, in `hipstr::bytes` and
  `hipstr::bstr`). Into an empty value, a source longer than the inline
  capacity has its buffer moved rather than copied whenever the target can
  hold it (4–15× faster than copying, and faster than `Vec::append`): a value of the same
  representation is moved (recognized by type at run time), a unique buffer
  changes backend in place, and a vector is adopted. A borrowed source is
  now copied, where `append(&mut Self)` used to swap it in for free.
- strings the library builds itself are written straight into the value
  instead of through a `String` that was then adopted (Wide, with its boxed
  header and spare capacity) or copied again (Small, Tiny):
  `from_utf16*` (1.4–2× faster), `replace`/`replacen` (up to 2× on short
  strings), and `to_lowercase`/`to_uppercase` of ASCII strings (copied once,
  then mapped in place: 1.1–2.7×). Non-ASCII case mapping still goes through
  std's loop, which is faster than mapping char by char.
- `into_vec` (and `From<Hip> for Vec`) of a Wide view starting inside a
  uniquely owned adopted vector reuses the vector (bytes moved to the front)
  instead of copying.
- `TryFrom<HipBytes> for String` checks the UTF-8 before taking the vector,
  so invalid bytes are no longer copied first.
- `From<HipBStr>` for `Arc<[u8]>` and `Rc<[u8]>` copies the bytes once, not
  twice.

## [0.10.0-alpha.2] - 2026-11-30

No API change. Two internal refactors, both using pointer APIs the crate's
`rust-version` already allows, so they are in before the API freezes.

### Changed

- `slice_ref`'s containment test is `<[T]>::subslice_range`: the private
  range computation, with its two `usize` casts, is gone, and
  `slice_ref_unchecked` measures its offset with
  `byte_offset_from_unsigned`. Tests pin the address-based semantics the old
  code implied: a piece of the same allocation outside the slice is not
  inside, an enclosing slice is not inside it, and an empty slice at its end
  is.
- vec-backed owners hand their allocation over with
  `Vec::{from_parts, into_parts}` instead of `from_raw_parts` plus a
  `ManuallyDrop` round trip, which also makes `Header::from_vec`'s "a vector
  pointer is never null" invariant visible in the type.

Reviewed against the 1.75 → 1.100 release notes; three further ideas were
dropped — a `byte_add` rename that says nothing new for `u8` buffers, an
`as_ref_unchecked` swap whose premise was wrong, and a branchless compaction
that measured up to 6.4× slower.

## [0.10.0-alpha.1] - 2026-11-30

The first pre-release of 0.10, published so its breaking changes can be
tried before they are final: the sealed pattern traits, the renames
(`enc::Str`, `*Bytes`, the `str` module) and the in-place path edits. The
API may still change in a later alpha; the notes below are 0.10's as they
stand now, and become `0.10.0` when it is cut.

### Added

- conversions to std's owned types that were missing: `From<HipStr>` for
  `Box<[u8]>` (`str::into_boxed_bytes`'s analogue), `TryFrom<HipBytes>` for
  `String` (std's `TryFrom<Vec<u8>> for String`, reusing an adopted buffer),
  and, for `bstr` byte strings, `From<HipBStr>` for `Box<[u8]>`, `Arc<[u8]>`
  and `Rc<[u8]>`, which only the plain byte family had
- `HipStr::replace` and `HipStr::replacen`, taking the crate's own patterns:
  for `HipStr`, `SmallStr` and `TinyStr` when the `hip` representation is
  enabled (the pattern module needs it; without `hip` there is no `HipStr`,
  and `Deref` still gives `str`'s `String`)
- `HipPath::to_string_lossy` and `HipPath::to_str`, borrowing the path when it
  is valid UTF-8 (they only came from `Path` through `Deref` before)
- `HipOsStr::to_ascii_lowercase` and `HipOsStr::to_ascii_uppercase`, returning a
  `HipOsStr` rather than an `OsString` (through `Deref` they used to build an
  `OsString`)
- `HipBStr::to_ascii_lowercase`, `to_ascii_uppercase` and the in-place
  `make_ascii_*`, returning a `HipBStr` rather than a `Vec<u8>`; the family had
  no case methods of its own

### Changed

- **breaking**: three renames for consistency: the `Utf8` encoding is
  `enc::Str` (the string aliases are `HipStr`, …, not `HipUtf8`), the
  byte-string aliases end in `Bytes` (`HipByt` → `HipBytes`, `SmallByt` →
  `SmallBytes`, `TinyByt` → `TinyBytes`, their `Local*` variants, and
  `InlineByt` → `InlineBytes`), and the `string` module is `str`, so the
  backend-generic aliases are `hipstr::str::HipStr<'a, B>`
- **breaking**: the `pattern` traits (`Pattern`, `ReversePattern`,
  `DoubleEndedPattern`) are sealed: their pieces are adopted as slices without
  checks, which only the crate's patterns can guarantee (a custom pattern
  returning a foreign piece panicked)
- **breaking**: `pattern::Adopt` is no longer part of the public API (sealed
  and `#[doc(hidden)]`): it is internal to the pattern iterators
- **breaking**: `backend::Counter` is a marker now: `incr`, `decr` and
  `is_unique` moved to a crate-internal `CounterOps`, which is its supertrait
  and therefore also its seal (no separate sealed trait). A `C: Counter` bound
  still exposes the methods; nothing but the marker appears in the API
- **breaking**: `replace` and `replacen` are inherent now, so a call that used
  to resolve through `Deref` to `str`'s and produce a `String` produces a
  `HipStr` instead (an annotated `String` binding or return type needs
  `.into()`)
- `Pattern::MatchIndices` is now `Iterator<Item = (usize, &'a str)>` (additive:
  the trait is sealed, so no implementor is affected)
- faster clones of thread-safe values: the reference count is incremented
  like std's `Arc` (a clone+drop was up to ~30% slower on one thread, ~50%
  with 4)
- `splice` no longer allocates for replacements up to 64 bytes
- faster bulk edits: `extend` appends iterators of 8 bytes or more in one
  bulk copy, and `retain`, `retain_mut`, `dedup_by`, `dedup_by_key` and
  `str::retain` compact through pointers, with an ASCII fast path for strings,
  instead of a bounds check per element: `retain` of 1 MiB is at `Vec`'s speed
  (~1.8× faster), `extend` of 64 KiB is ~120× faster (2.4× `Vec`, which
  specialises slice iterators), `dedup` with repeats is ~2.3× faster (1.05×
  `Vec`); `extend` of a large iterator now leaves the value unchanged if the
  iterator panics (the element-by-element path keeps the bytes pushed so far)
- `push` writes in place when the value is inline or uniquely owned, reading
  the discriminant once instead of once per step of the general path: 4096
  one-byte pushes into reserved room went from 9.7 ns to ~2.8 ns per byte
  (~3.7× slower than `Vec`, which needs no representation check at all). For a
  run of bytes, `push_slice`/`extend` copy in bulk, and writing through
  `spare_capacity_mut` in chunks avoids the per-byte check; both are
  documented on `push`
- path editing happens in place on Unix (`push`, `extend`, `set_file_name`,
  `set_extension`, `add_extension`) instead of going through a `PathBuf`:
  repeated edits are no longer quadratic for the 2- and 1-word types
  (`push` is ~9× faster for 200 components)

### Fixed

- `set_extension`/`add_extension` validate the extension before looking for a
  file name, like `PathBuf` (a separator in the extension of a path without a
  file name returned `false` instead of panicking)
- every public item is documented, including the `pattern` traits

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

[Unreleased]: https://github.com/polazarus/hipstr/compare/0.10.0-rc.1...HEAD
[0.10.0-rc.1]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-rc.1
[0.10.0-alpha.7]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-alpha.7
[0.10.0-alpha.6]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-alpha.6
[0.10.0-alpha.5]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-alpha.5
[0.10.0]: https://github.com/polazarus/hipstr/compare/0.9.0...0.10.0
[0.10.0-alpha.4]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-alpha.4
[0.10.0-alpha.3]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-alpha.3
[0.10.0-alpha.2]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-alpha.2
[0.10.0-alpha.1]: https://github.com/polazarus/hipstr/releases/tag/0.10.0-alpha.1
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
