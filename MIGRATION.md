# Migrating from hipstr 0.8

The new version keeps the type names (`HipStr`, `HipBytes`, `HipOsStr`,
`HipPath`, `LocalHipStr`, …) and most of their API. They are now aliases of
one generic type, `hipstr::Hip<E, R>` (encoding × representation), which also
provides smaller sizes and std's full API.

## From 0.9 to 0.10

The `pattern` traits (`Pattern`, `ReversePattern`, `DoubleEndedPattern`) are
sealed: `HipStr::split` and friends adopt the pieces a pattern returns as
slices *without checks*, which only the crate's own patterns guarantee.

| 0.9 | Now |
|---|---|
| `impl Pattern for MyPattern` | not possible: pass a `char`, a `&str`, a `&[char]` or a `FnMut(char) -> bool` |
| `impl ReversePattern` / `impl DoubleEndedPattern` | same |
| `hipstr::pattern::Adopt` | internal (sealed, `#[doc(hidden)]`) |

Three renames, for consistency with the family names (`str`, `bytes`): the
`Utf8` encoding is `enc::Str`, the byte-string aliases end in `Bytes` rather
than `Byt`, and the `string` module is `str`.

| 0.9 | Now |
|---|---|
| `enc::Utf8` | `enc::Str` |
| `HipByt`, `SmallByt`, `TinyByt` | `HipBytes`, `SmallBytes`, `TinyBytes` |
| `LocalHipByt`, `LocalSmallByt`, `LocalTinyByt` | `LocalHipBytes`, `LocalSmallBytes`, `LocalTinyBytes` |
| `InlineByt` | `InlineBytes` |
| `hipstr::string` | `hipstr::str` |

`mutate()` edits in place. It used to hand out a `RefMut` dereferencing to
the std owned type (`String`, `Vec<u8>`, `OsString`, `PathBuf`), which cost a
copy out and back (and turned a thin buffer into an adopted vector); it now
returns a `HipMut` guard with the type's own mutating methods, working on the
value's storage.

| 0.9 | Now |
|---|---|
| `hipstr::str::RefMut` (and in every family module) | `hipstr::HipMut` (also re-exported by the family modules) |
| `let r = s.mutate(); r.some_string_method()` | the same call when `HipMut` has it (`push`, `push_str`, `pop`, `truncate`, `reserve`, `extend`, `write!`, …); otherwise `let mut owned = String::from(s); …; s = owned.into();` |
| `&*r` is `&String` / `&PathBuf` / … | `&*r` is `&str` / `&Path` / … (the slice type) |
| `HipCStr::mutate` | removed (C strings have no mutating method) |

Errors from consuming conversions now preserve the Hip value through
`ConvertError`:

| 0.9 | Now |
|---|---|
| `String::try_from(hip_bytes)` → `Utf8Error` | `ConvertError<HipBytes, Utf8Error>` (`reason()`, `into_source()`) |
| `String::try_from(hip_cstr)` → `IntoStringError` | `ConvertError<HipCStr, Utf8Error>` (the source is the `HipCStr`, not a `CString`) |
| `HipBStr` / `HipCStr` / `HipOsStr` / `HipPath` `into_str()` → `Result<HipStr, Self>` | removed; use `HipStr::try_from(value)` / `.try_convert()`, returning `Result<HipStr, ConvertError<Self, Utf8Error>>` (`into_source()`, `reason()`, `map_reason()`) |
| `FromUtf8Error<R>` struct | alias for `ConvertError<HipBytes, Utf8Error>`, keeping `as_bytes`, `into_bytes` and `utf8_error` |

The inherent consuming conversions were removed in favor of `From`/`TryFrom`:

| 0.9 | Now |
|---|---|
| `HipStr::into_string()` → `String` | `String::from(hip_str)` (or `.into()`) |
| `HipCStr::into_string()` → `Result<String, IntoStringError>` | `String::try_from(hip_cstr)` (`ConvertError<HipCStr, Utf8Error>`); `CString::from(hip_cstr).into_string()` for std's error |
| `HipOsStr::into_string()` → `Result<String, Self>` | `String::try_from(hip_osstr)` (`ConvertError<HipOsStr, Utf8Error>`) |
| `HipPath::into_string()` → `Result<String, Self>` | `String::try_from(hip_path)` (`ConvertError<HipPath, Utf8Error>`) |
| `HipBStr` / `HipCStr` / `HipOsStr` / `HipPath` `into_str()` | `HipStr::try_from(...)` / `.try_convert()` |
| `HipBytes::into_vec()` | `Vec::from(hip_bytes)` |
| `HipStr::into_bytes()` | `HipBytes::from(hip_str)` (or `Vec::from` for `Vec<u8>`) |
| `HipBStr::into_bstring()` / `into_bytes()` | `BString::from(hip_bstr)` / `HipBytes::from(hip_bstr)` |
| `HipCStr::into_c_string()` / `into_bytes()` | `CString::from(hip_cstr)` / `HipBytes::from(hip_cstr)` (drops NUL); `into_bytes_with_nul()` remains |
| `HipOsStr::into_os_string()` / `into_bytes()` | `OsString::from(hip_osstr)` / `HipBytes::from(hip_osstr)` |
| `HipPath::into_path_buf()` / `into_os_string()` / `into_os_str()` | `PathBuf::from(hip_path)` / `OsString::from(hip_path)` / `HipOsStr::from(hip_path)` |
| `into_boxed_slice` / `into_boxed_str` / `into_boxed_c_str` / `into_boxed_os_str` / `into_boxed_path` | `Box::from(hip)` (`Box::<[u8]>`, `Box::<str>`, `Box::<CStr>`, `Box::<OsStr>`, `Box::<Path>`) |

`HipBStr` also has `TryFrom<HipBStr> for String`; `HipBytes` already did.
Family `From`/`TryFrom` conversions keep the representation and backend; for a
different size or backend use the matching alias (`SmallStr`, `LocalHipStr`, …)
or `Hip::convert`/`try_convert`.

`HipBStr::from_static` now takes a `&'static [u8]` byte literal; use
`HipBStr::borrowed(&BStr)` for a `BStr` slice.

Two crate-root re-exports were removed:

| 0.9 | Now |
|---|---|
| `hipstr::Inline` | `hipstr::inline::Inline` (the root `Inline*` aliases, `InlineStr`, …, are unchanged) |
| `hipstr::Repr` | crate-internal: name a representation with `Wide`, `Small` or `Tiny` |

On Windows, the safe conversions from bytes to OS strings and paths accept
only valid UTF-8, as on every platform but Unix and WASI (where any bytes are
an OS string, unchanged). Validated UTF-8 is an OS string by std's documented
contract; well-formed WTF-8 relied on std's undocumented encoding (see the
`os_string::windows` page).

| 0.9 | Now |
|---|---|
| `HipOsStr::try_from(hip_bytes)`, `HipPath::try_from(…)`, `try_convert` (from `HipBytes`, `HipBStr`, `HipCStr`) on Windows: well-formed WTF-8, failing with `OsStrError` | valid UTF-8 only, failing with `Utf8Error` |
| `OsStrError` | removed (`Utf8Error`) |
| bytes from `OsStr::as_encoded_bytes` (lone surrogates included) back into a `HipOsStr` | `unsafe { HipOsStr::from_encoded_unchecked(bytes) }`: no check, no copy, the representation is kept; convert the result for a `HipPath` |

Nothing else changes: the rest of this page covers 0.8 → 0.9, and it still
applies.

## Things that no longer compile

| 0.8 | Now |
|---|---|
| `features = ["unstable"]` | removed (it has had no effect since 0.5): drop it |
| `s.into_string()` → `Result<String, Self>` | `s.into_string()` → `String` in 0.9 (O(1) when possible, else copies; in 0.10 all inherent consuming conversions, including `into_string`, `into_vec`, `into_os_string`, `into_path_buf` and `into_str`, are removed in favor of `From`/`TryFrom`, see above) |
| `os.to_str()` → `Option<HipStr>` | `os.to_str()` → `Option<&str>` (std's); to keep the storage use `HipStr::try_from(os)` / `.try_convert()` (`into_str` was removed in 0.10) |
| `hipstr::vecs`, `hipstr::smart`, `hipstr::common` | removed (internal) |
| `hipstr::Local`, `hipstr::ThreadSafe` | `hipstr::Rc`, `hipstr::Arc` |
| `HipBytes` deref to `BStr` (`bstr` feature) | `HipBStr` (derefs to `BStr`), or `bytes.as_ref()` as `&BStr` |
| `HipStr: Borrow<BStr>` | `AsRef<BStr>`, comparisons with `BStr` (the `Borrow` impl broke hashing) |
| `HipPath: Borrow<OsStr>` | `AsRef<OsStr>`, comparisons (same reason) |
| backend-generic `str::HipStr<'a, B>` | unchanged; also `str::SmallStr<'a, B>`, `str::TinyStr<B>` |
| `try_reserve` on the old internal vectors | `try_reserve` on every type, returning std's `TryReserveError` |
| `HipStr::try_from(bytes)` error: `FromUtf8Error` (bytes back with `into_bytes`) | `ConvertError<HipBytes, Utf8Error>` (`into_source()`, `reason()`); same for every `TryFrom` between families. `HipStr::from_utf8` keeps the `FromUtf8Error` alias (now a `ConvertError`) |

Writing generic code over the old types: name the generic type
`Hip<E, R>` with `E: hipstr::enc::Encoding` and a concrete representation type
(`Wide<'a, B>`, `Small<'a, B>` or `Tiny<B>`) with its backend `B`. The
representation types `Wide`, `Small` and `Tiny` are public; the `Repr` trait
and its operations are crate-internal behind `ReprOps`. The `Repr` trait is not
part of the public API and is no longer re-exported at the crate root. The
family aliases (`str::HipStr<'a, B>`, `str::SmallStr<'a, B>`, …) remain the
usual way to name a value.

Internal machinery is not public API:

| Previously | Now |
|---|---|
| `backend::BackendImpl`, `backend::{Counter, InitPrefix, UpdateResult, Count, AtomicCount, One}` | crate-private; use `Arc`, `Rc` or `Unique` (opaque marker types) with the family aliases |
| `backend::CounterOps` | crate-private |
| `ByteVec::{appended_bytes, clear_appended, take_repr}` | crate-private behind an opaque `ByteVec` marker bound for `append` |
| `Repr` and its operations (`from_slice`, `push`, `reserve`, …) | crate-private behind `ReprOps`; not re-exported at the root |

With `default-features = false`, enable the representations (`hip`, `small`,
`tiny`) and families (`bytes`, `str`, `cstr`, `osstr`, `path`) you use: in
0.8, `default-features = false` only turned `std` off. For example,
`features = ["hip", "str"]` gives `HipStr` without `std`. `osstr` and `path`
imply `std`.

## Things that behave differently

- **Getting buffers back.** `From<String>`, `From<Vec<u8>>`, `From<PathBuf>`,
  … still take the buffer without copying for the 3-word types (`HipStr`, …);
  `String::from`/`TryFrom`, `Vec::from`, and the other `From`/`TryFrom`
  conversions give it back in O(1) if it is still uniquely owned, and copy
  otherwise instead of failing. The new 2- and 1-word types (`SmallStr`,
  `TinyStr`, …) always copy,
  both ways.
- **Capacity.** `capacity()` of a shared value is its length (writing needs a
  copy first). Heap capacities may be rounded up: `with_capacity(42)` may
  report 48.
- **Mutable access.** Strings, byte strings and `HipBStr` now implement
  `DerefMut`, `AsMut` and `BorrowMut`, copy-on-write: `&mut *s`, `s[0] = b'x'`
  or `for b in &mut bytes` copy a borrowed or shared value first, exactly
  like `to_mut_str`/`to_mut_slice`.
- **MSRV** is 1.100 and the crate uses edition 2024.

## New

- Smaller sizes: `SmallStr` (2 words: inline up to 15 bytes, borrowed or
  shared, no O(1) slicing) and `TinyStr` (1 word: inline up to 7 bytes or
  shared, never borrowed), for every family; `Local*` variants use `Rc`.
- C strings (`HipCStr`, …) and, with the `bstr` feature, `HipBStr`, ….
- The std API of `String`, `Vec<u8>`, `CString`, `OsString`, `PathBuf`:
  see `compat/LEDGER.md` for the full list.
