# `hipstr`

[![Rust](https://github.com/polazarus/hipstr/actions/workflows/basic.yml/badge.svg)](https://github.com/polazarus/hipstr/actions/workflows/basic.yml)
[![Clippy & Miri](https://github.com/polazarus/hipstr/actions/workflows/analysis.yml/badge.svg)](https://github.com/polazarus/hipstr/actions/workflows/analysis.yml)
[![codecov](https://codecov.io/gh/polazarus/hipstr/branch/main/graph/badge.svg?token=Z7YUHB4YUD)](https://codecov.io/gh/polazarus/hipstr)
[![Docs](https://img.shields.io/docsrs/hipstr)](https://docs.rs/hipstr)
![MIT OR Apache-2.0](https://img.shields.io/crates/l/hipstr)

Yet another string type for Rust 🦀: cheap to clone, to borrow and to slice,
with small strings stored inline, and the std API (copy-on-write).

| Family | 3 words | 2 words | 1 word | Mirrors |
|---|---|---|---|---|
| strings | `HipStr` | `SmallStr` | `TinyStr` | `String` |
| byte strings | `HipBytes` | `SmallBytes` | `TinyBytes` | `Vec<u8>` |
| C strings | `HipCStr` | `SmallCStr` | `TinyCStr` | `CString` |
| OS strings | `HipOsStr` | `SmallOsStr` | `TinyOsStr` | `OsString` |
| paths | `HipPath` | `SmallPath` | `TinyPath` | `PathBuf` |
| `bstr` strings | `HipBStr` | `SmallBStr` | `TinyBStr` | `BString` |

## Representations

A value is inline, borrowed or a shared heap buffer, depending on its size:

| Size | Inline (64-bit) | Borrows | O(1) slicing | Adopts `String`/`Vec` |
|---|---|---|---|---|
| 3 words (`Hip*`) | 23 bytes | yes | yes | yes (no copy) |
| 2 words (`Small*`) | 15 bytes | yes | no | no (copies) |
| 1 word (`Tiny*`) | 7 bytes | no | no | no (copies) |

C strings reserve one inline byte for their NUL terminator (22, 14 and 6
content bytes respectively). `Option<T>` is as large as `T`. Heap buffers are
reference counted: atomically by default (`Arc`), or not with the `Local*`
aliases (`Rc`); the `Unique` backend has no counter (clones copy, and slices
copy instead of sharing). Fixed-capacity,
never-allocating `InlineStr`, `InlineBytes`, … (up to 254 bytes, mostly `const`)
complete the set. Conversions between families, sizes and backends keep the
buffer whenever the target can hold it.

Upgrading from 0.8 or 0.9? See [MIGRATION.md](MIGRATION.md).

## Example

```rust
use hipstr::{HipStr, SmallStr};

let hello = HipStr::borrowed("Hello world"); // no copy, `const` too
let world = hello.slice(6..); // no copy
assert_eq!(world, "world");

let mut s = SmallStr::from(format!("Hello {world}"));
s.replace_range(..5, "Goodbye"); // `String`'s API, copy-on-write
assert_eq!(s, "Goodbye world");
```

## Cargo features

Default: every size and std family, and `std` (`bstr` is opt-in).

- sizes: `hip` (3 words), `small` (2 words), `tiny` (1 word)
- families: `bytes`, `str`, `cstr`, `osstr` (implies `std`), `path` (implies
  `osstr`)
- `std`: use `std` rather than `core` and `alloc` (`no_std` otherwise), and
  more trait implementations

Opt-in:

- `bstr`: the `bstr` family and compatibility with
  [`bstr`](https://github.com/BurntSushi/bstr)
- `serde`: [`serde`](https://serde.rs) support
- `borsh`: [`borsh`](https://borsh.io) support
- `loom`: testing only, for the loom tests
  (`RUSTFLAGS='--cfg loom' cargo test --release --features loom loom`)

## Safety

The compact representations use `unsafe` code (tagged pointers, bit-packed
inline buffers), confined to the storage/representation and checked
conversion/slicing layers. It is tested on 32- and 64-bit, little- and
big-endian targets, with [Miri]
[loom], differential tests against `Vec<u8>`/`String`, and full line
coverage. Std parity is tracked in [`compat/LEDGER.md`](compat/LEDGER.md).

## License

MIT OR Apache-2.0

[Miri]: https://github.com/rust-lang/miri
[loom]: https://github.com/tokio-rs/loom
