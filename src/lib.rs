//! Yet another **string type** for Rust 🦀
//!
//! * no copy and `const` **literal wrapping**
//! * no alloc **small strings** (up to _23 bytes_ on 64-bit platforms)
//! * no copy **owned slices**
//! * three sizes: 3 words, 2 words or a single word
//! * a niche: `Option<HipStr>` and `HipStr` have the same size
//!
//! Also byte strings, C strings, OS strings, paths, too!
//!
//! # Examples
//!
//! ```rust
//! use hipstr::HipStr;
//!
//! let simple_greetings = HipStr::borrowed("Hello world");
//! let clone = simple_greetings.clone(); // no copy
//! std::thread::spawn(move || { println!("{}", clone); });
//!
//! let user = "John";
//! let greetings = HipStr::from(format!("Hello {user}, welcome aboard the crew!"));
//! let user = greetings.slice(7..); // no copy: the slice shares the buffer
//! drop(greetings); // the slice is _owned_, it exists even if greetings disappear
//!
//! let chars = user.chars().count(); // "inherits" `&str` methods
//! ```
//!
//! # Three Sizes
//!
//! Each family (strings, byte strings, C strings, OS strings, paths) comes in
//! three sizes:
//!
//! | Size    | Types                              | Inline (64-bit) | Borrowed | Slicing      | Adopts `String`/`Vec` |
//! |---------|------------------------------------|-----------------|----------|--------------|-----------------------|
//! | 3 words | [`HipStr`], [`HipBytes`], …          | 23 bytes        | yes      | yes          | yes                   |
//! | 2 words | [`SmallStr`], [`SmallBytes`], …      | 15 bytes        | yes      | no           | no (copies)           |
//! | 1 word  | [`TinyStr`], [`TinyBytes`], …        | 7 bytes         | no       | no           | no (copies)           |
//!
//! C strings reserve one inline byte for their NUL terminator (22, 14 and 6
//! content bytes respectively). Slicing a 3-word value gives an owned value
//! that shares its parent's buffer, so it outlives it; a slice short enough to
//! fit inline is copied inline instead, which keeps every value normalized.
//! The `Unique` backend copies instead of sharing.
//!
//! Every size has the same niche: `Option<T>` is as large as `T`.
//!
//! For values that never allocate, the [`inline`] module has fixed-capacity
//! types — [`InlineStr`], [`InlineBytes`], [`InlineCStr`], … — with a mostly
//! `const` API and any capacity up to 254 bytes (`inline::InlineStr<N>`).
//!
//! # Representations
//!
//! A value is either
//!
//! - an inline sequence (up to `inline_capacity()` bytes),
//! - a borrowed slice (3- and 2-word types),
//! - or a shared heap buffer (cheaply clonable). The 3-word types may adopt a
//!   [`Vec`] without copying (`From<String>`, `From<Vec<u8>>`, …; back with
//!   `Vec::from` and the other `From`/`TryFrom` conversions); the 2- and 1-word
//!   types always copy into their own buffers, which keeps their reads to a
//!   pointer and a length.
//!
//! The shared reference can be thread-safe or not, depending on the backend.
//!
//! Most operations keep values **normalized**, that is, if the value is not
//! borrowed, the inline representation is preferred when possible. Empty
//! non-borrowed values are inline; a 3-word value borrowed from an empty slice
//! stays borrowed.
//!
//! [`Vec`]: alloc::vec::Vec
//!
//! # Conversions
//!
//! Every family, representation and backend converts to every other one with
//! [`Hip::convert`] (or [`Hip::try_convert`] when the bytes must be checked,
//! e.g. bytes to a string), and with the matching `From`/`TryFrom` impls. The
//! buffer is kept whenever the target can hold it: see the [`convert`] module
//! for the rules.
//!
//! ```rust
//! use hipstr::{HipBytes, HipStr, TinyStr};
//!
//! let s = HipStr::from("a string long enough to live on the heap");
//! let tiny = TinyStr::from(s.clone()); // shares the buffer
//! assert_eq!(tiny.as_ptr(), s.as_ptr());
//! let bytes: HipBytes = s.into(); // same bytes, same buffer
//! assert_eq!(bytes.as_ptr(), tiny.as_ptr());
//! ```
//!
//! # Three Backends
//!
//! The crate provides three backends:
//!
//! - `Arc` (atomic reference counting)
//! - `Rc` (reference counting)
//! - `Unique` (unique reference, clones copy)
//!
//! The crate root provides type aliases for the first two:
//!
//! - `hipstr::HipStr`, `hipstr::SmallStr`, `hipstr::TinyStr`, … with `Arc`,
//! - `hipstr::LocalHipStr`, `hipstr::LocalSmallStr`, … with `Rc`.
//!
//! Each family module also has backend-generic aliases, e.g.
//! [`str::HipStr<'a, B>`][str::HipStr].
//!
//! # Std Compatibility
//!
//! Each family mirrors the API of its std counterpart: `Vec<u8>`, `String`,
//! `CString`, `OsString`, `PathBuf` (and `bstr`'s `BString`). Inherent methods
//! have the same names, with signatures adapted where ownership or storage
//! differs (for example `as_mut_ptr`/`as_mut_slice` return `Option`, owned
//! conversions such as `into_vec`/`into_bytes`/`into_path_buf` are provided as
//! `From`/`TryFrom` impls instead of inherent methods, `HipCStr::new()` takes
//! no argument, `CStr::as_ptr` is shadowed by the generic byte pointer, and
//! `concat`/`join` are associated constructors), the borrowed type's
//! methods are reached through `Deref`, and the std trait impls (comparisons,
//! `Extend`, `FromIterator`, `From`/`TryFrom`, `fmt::Write`, `io::Write`,
//! `IntoIterator`, `Add`, …) are provided. Mutating methods are
//! copy-on-write: a borrowed or shared value is copied first. Bytes, `str` and
//! `BStr` values also dereference mutably, with the same copy-on-write
//! semantics.
//!
//! The few std methods that cannot apply (raw parts, allocator parameters,
//! `String::as_mut_vec`, …) are listed with the reason in the crate's
//! `compat/LEDGER.md`, which CI checks against std's rustdoc.
//!
//! # Platform Support
//!
//! This crate is only supported on platforms where:
//!
//! - pointers have the same memory size as `usize`,
//! - pointer alignment requirement is strictly greater than **2**.
//!
//! The `Arc` backend and the crate-root aliases (`HipStr`, `SmallStr`, …)
//! additionally require pointer-width atomics (`target_has_atomic = "ptr"`).
//! Without them, use the family aliases with `Rc` or `Unique`.
//!
//! For now, most common architectures are like that. However, `hipstr` will not
//! work on new and future architectures relying on large tagged pointers (e.g.
//! CHERI 128-bit pointers).
//!
//! # Features
//!
//! Each representation and each family can be disabled. All sizes and std
//! families are enabled by default (`bstr` is opt-in); with
//! `default-features = false`, enable the ones you use:
//!
//! | Feature | Enables | Implies |
//! |---------|---------|---------|
//! | `hip`   | 3-word types (`HipStr`, `HipBytes`, …) and slicing | |
//! | `small` | 2-word types (`SmallStr`, …) | |
//! | `tiny`  | 1-word types (`TinyStr`, …) | |
//! | `bytes` | byte strings (`HipBytes`, `InlineBytes`, …) | |
//! | `str`   | strings (`HipStr`, `InlineStr`, …) | |
//! | `cstr`  | C strings (`HipCStr`, `InlineCStr`, …) | |
//! | `osstr` | OS strings (`HipOsStr`, `InlineOsStr`, …) | `std` |
//! | `path`  | paths (`HipPath`, `InlinePath`, …) | `osstr` |
//! | `bstr` (not default) | `bstr` byte strings (`HipBStr`, …), see below | |
//!
//! A family's module and aliases exist with its feature and each enabled
//! representation, and conversions between two families need both. The
//! low-level encoding markers (`enc::Bytes`, `enc::Str`, `enc::CStr`) and the
//! generic `Hip`/`Inline` types remain nameable so feature-gated methods can be
//! generated, but their cross-family methods require the relevant family
//! feature; the fixed-capacity `Inline*` aliases follow their family features.
//! Docs built with fewer features still mention the items they leave out, and
//! link them to their page on docs.rs, which is built with every feature.
//!
//! Other features:
//!
//! * `std` (default): uses `std` rather than `core` and `alloc`, and also
//!   provides more trait implementations (for comparison, conversions)
//! * `serde`: provides serialization/deserialization support with [`serde`](https://serde.rs)
//! * `borsh`: provides serialization/deserialization support with [`borsh`](https://borsh.io)
//! * `bstr`: provides compatibility with [BurntSushi's bstr
//!   crate](https://github.com/BurntSushi/bstr), and the `HipBStr`,
//!   `SmallBStr` and `TinyBStr` byte strings, which dereference to
//!   `bstr::BStr`
//! * `loom`: testing only, for the [loom](https://docs.rs/loom) tests, run
//!   with `RUSTFLAGS="--cfg loom" cargo test --release --all-features --features loom loom`;
//!   without that flag it has no effect and builds nothing
//!
#![doc = crate::doc_links::hip_str!()]
#![doc = crate::doc_links::hip_bytes!()]
#![doc = crate::doc_links::small_str!()]
#![doc = crate::doc_links::small_bytes!()]
#![doc = crate::doc_links::tiny_str!()]
#![doc = crate::doc_links::tiny_bytes!()]
#![doc = crate::doc_links::inline_str!()]
#![doc = crate::doc_links::inline_bytes!()]
#![doc = crate::doc_links::inline_cstr!()]
#![doc = crate::doc_links::str_hip!("str::HipStr")]
#![doc = crate::doc_links::hip_convert!()]
#![doc = crate::doc_links::hip_try_convert!()]
#![no_std]
#![cfg_attr(coverage_nightly, feature(coverage_attribute))]
// docs.rs: feature labels on gated items (`doc_cfg` includes the former
// `doc_auto_cfg`, removed in Rust 1.92)
#![cfg_attr(docsrs, feature(doc_cfg))]
// The crate-wide lints are in `Cargo.toml` (`[lints]`), except two. Missing
// docs are for the library only: in `Cargo.toml` it would also ask for docs on
// every integration test and bench.
//
// Exceptions are allowed at most per module, where they apply:
// - `clippy::redundant_pub_crate`: `pub(crate)` inside a private module is
//   deliberate, since `pub` would read as public API. Every internal helper
//   has the narrowest visibility it compiles with, `#[cfg(test)]` where only
//   the tests use it, and `#[doc(hidden)]` only where a public trait forces it
//   to be public.
// - `private_bounds`: public markers (`Backend`, `ByteVec`) and generic types
//   are bounded by crate-private operation traits (`BackendOps`, `ReprOps`,
//   `ByteVecOps`), which keeps the operations out of the documented API and
//   seals them while the public types stay nameable.
#![warn(missing_docs)]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

// first: the macros are in scope for the modules declared after
#[macro_use]
mod doc_links;

#[cfg_attr(
    not(any(feature = "hip", feature = "small", feature = "tiny")),
    allow(dead_code, reason = "no representation feature: no type uses this")
)]
pub mod backend;
#[cfg(feature = "bstr")]
pub mod bstr;
#[cfg(feature = "bytes")]
pub mod bytes;
pub mod convert;
#[cfg(feature = "cstr")]
pub mod cstr;
pub mod enc;
pub mod hip;
pub mod hip_mut;
pub mod inline;
#[cfg(feature = "osstr")]
pub mod os_string;
#[cfg(feature = "path")]
pub mod path;
#[cfg(feature = "str")]
pub mod pattern;
#[cfg_attr(
    not(any(feature = "hip", feature = "small", feature = "tiny")),
    allow(dead_code, reason = "no representation feature: no type uses this")
)]
mod repr;
#[cfg(any(feature = "bytes", feature = "str", feature = "bstr"))]
pub mod slice;
#[cfg(feature = "str")]
pub mod str;

#[cfg(feature = "borsh")]
mod borsh_impl;
#[cfg(feature = "bstr")]
mod bstr_impl;
#[cfg(any(
    feature = "bytes",
    feature = "str",
    feature = "cstr",
    feature = "osstr",
    feature = "bstr"
))]
mod cmp;
mod family;
#[cfg(feature = "serde")]
mod serde_impl;
mod std_traits;
#[cfg(feature = "str")]
mod string_ops;
#[cfg(all(feature = "str", feature = "hip"))]
mod string_pattern;
#[cfg(any(feature = "bytes", feature = "bstr"))]
mod vec_ops;

// Internal vector machinery (ported from the `hipvec` branch, copy-only).
// Its doc examples are `ignore`d: the items are not public.
mod buf;
#[cfg_attr(
    not(any(feature = "hip", feature = "small", feature = "tiny")),
    allow(dead_code, reason = "no representation feature: no type uses this")
)]
mod common;
#[cfg_attr(
    not(any(feature = "hip", feature = "small", feature = "tiny")),
    allow(dead_code, reason = "no representation feature: no type uses this")
)]
mod inline_buf;
#[cfg_attr(
    not(any(feature = "hip", feature = "small", feature = "tiny")),
    allow(dead_code, reason = "no representation feature: no type uses this")
)]
mod thin;

#[cfg(test)]
mod tests;

// compile-time thread-safety checks (doctests and a unit test)
#[cfg(any(test, doctest))]
mod thread_safety;

/// The README's examples, run as doctests (the README is not part of the
/// docs: its links are for GitHub and crates.io).
///
/// Like every doctest of the crate, it assumes the default features; narrower
/// feature sets are covered by `cargo hack check` and the doc sweep instead
/// (see `AGENTS.md`).
#[cfg(all(doctest, feature = "hip", feature = "small", feature = "str"))]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

#[cfg(all(loom, not(feature = "loom")))]
compile_error!("`--cfg loom` needs the `loom` feature (`--features loom`)");

#[cfg(all(
    test,
    not(all(
        feature = "hip",
        feature = "small",
        feature = "tiny",
        feature = "bytes",
        feature = "str",
        feature = "cstr",
        feature = "osstr",
        feature = "path",
    ))
))]
compile_error!("the test suite needs the default features (narrower sets are only checked)");

#[cfg(target_has_atomic = "ptr")]
pub use backend::Arc;
pub use backend::{Backend, Rc, Unique};
pub use convert::{ConvertError, InlineConvertError, InteriorNulError};
pub use hip::Hip;
pub use hip_mut::HipMut;
pub use inline::CapacityError;
/// 2-word representation (inline, borrowed or shared).
#[cfg(feature = "small")]
pub use repr::Small;
/// 1-word representation (inline or shared; never borrows).
#[cfg(feature = "tiny")]
pub use repr::Tiny;
/// 3-word representation (inline, borrowed or shared; O(1) slicing).
#[cfg(feature = "hip")]
pub use repr::Wide;
#[cfg(any(feature = "bytes", feature = "str", feature = "bstr"))]
pub use slice::{SliceError, SliceErrorKind};
#[cfg(all(feature = "bytes", feature = "str"))]
pub use str::FromUtf8Error;

/// Inline string of up to 23 bytes (24 bytes in all); any capacity with
/// [`inline::InlineStr<N>`](inline::InlineStr).
#[cfg(feature = "str")]
pub type InlineStr = inline::InlineStr;
#[cfg(feature = "bytes")]
/// Inline byte string of up to 23 bytes; see [`inline::InlineBytes<N>`](inline::InlineBytes).
pub type InlineBytes = inline::InlineBytes;
#[cfg(feature = "cstr")]
/// Inline C string of up to 22 bytes and its NUL; see [`inline::InlineCStr<N>`](inline::InlineCStr).
pub type InlineCStr = inline::InlineCStr;
/// Inline `bstr` byte string of up to 23 bytes; see [`inline::InlineBStr<N>`](inline::InlineBStr).
#[cfg(feature = "bstr")]
pub type InlineBStr = inline::InlineBStr;
/// Inline OS string of up to 23 bytes; see [`inline::InlineOsStr<N>`](inline::InlineOsStr).
#[cfg(feature = "osstr")]
pub type InlineOsStr = inline::InlineOsStr;
/// Inline path of up to 23 bytes; see [`inline::InlinePath<N>`](inline::InlinePath).
#[cfg(feature = "path")]
pub type InlinePath = inline::InlinePath;

/// Declares the public aliases of one family: 3 sizes × {`Arc`, `Rc`}.
#[cfg(any(
    feature = "bytes",
    feature = "str",
    feature = "cstr",
    feature = "osstr",
    feature = "bstr"
))]
///
/// The backend is fixed (no default type parameter): defaults of type aliases
/// do not drive inference in expressions such as `HipStr::from("…")`. The
/// backend-generic aliases live in each family module.
macro_rules! aliases {
    ($m:ident, $wide:ident, $small:ident, $tiny:ident, $lwide:ident, $lsmall:ident, $ltiny:ident) => {
        #[doc = concat!("Thread-safe 3-word [`", stringify!($m), "::", stringify!($wide), "`] (`Arc` backend): inline, borrowed or shared; slices share the parent's buffer.")]
        #[cfg(all(feature = "hip", target_has_atomic = "ptr"))]
        pub type $wide<'a> = $m::$wide<'a, Arc>;
        #[doc = concat!("Thread-safe 2-word [`", stringify!($m), "::", stringify!($small), "`] (`Arc` backend): inline, borrowed or shared, no slicing.")]
        #[cfg(all(feature = "small", target_has_atomic = "ptr"))]
        pub type $small<'a> = $m::$small<'a, Arc>;
        #[doc = concat!("Thread-safe 1-word [`", stringify!($m), "::", stringify!($tiny), "`] (`Arc` backend): inline or shared, no borrowing.")]
        #[cfg(all(feature = "tiny", target_has_atomic = "ptr"))]
        pub type $tiny = $m::$tiny<Arc>;
        #[doc = concat!("Thread-local 3-word [`", stringify!($m), "::", stringify!($wide), "`] (`Rc` backend): inline, borrowed or shared; slices share the parent's buffer.")]
        #[cfg(feature = "hip")]
        pub type $lwide<'a> = $m::$wide<'a, Rc>;
        #[doc = concat!("Thread-local 2-word [`", stringify!($m), "::", stringify!($small), "`] (`Rc` backend): inline, borrowed or shared, no slicing.")]
        #[cfg(feature = "small")]
        pub type $lsmall<'a> = $m::$small<'a, Rc>;
        #[doc = concat!("Thread-local 1-word [`", stringify!($m), "::", stringify!($tiny), "`] (`Rc` backend): inline or shared, no borrowing.")]
        #[cfg(feature = "tiny")]
        pub type $ltiny = $m::$tiny<Rc>;
    };
}

/// Declares the backend-generic aliases of one family, in its module.
#[cfg(any(
    feature = "bytes",
    feature = "str",
    feature = "cstr",
    feature = "osstr",
    feature = "bstr"
))]
macro_rules! generic_aliases {
    ($enc:ty, $wide:ident, $small:ident, $tiny:ident, $what:literal) => {
        #[doc = concat!("3-word ", $what, ": inline, borrowed or shared; slices share the parent's buffer (the `Unique` backend copies).")]
        #[cfg(feature = "hip")]
        pub type $wide<'a, B> = $crate::hip::Hip<$enc, $crate::Wide<'a, B>>;
        #[doc = concat!("2-word ", $what, ": inline, borrowed or shared.")]
        #[cfg(feature = "small")]
        pub type $small<'a, B> = $crate::hip::Hip<$enc, $crate::Small<'a, B>>;
        #[doc = concat!("1-word ", $what, ": inline or shared (no borrowing).")]
        #[cfg(feature = "tiny")]
        pub type $tiny<B> = $crate::hip::Hip<$enc, $crate::Tiny<B>>;
    };
}
#[cfg(any(
    feature = "bytes",
    feature = "str",
    feature = "cstr",
    feature = "osstr",
    feature = "bstr"
))]
pub(crate) use generic_aliases;

#[cfg(feature = "str")]
aliases!(
    str,
    HipStr,
    SmallStr,
    TinyStr,
    LocalHipStr,
    LocalSmallStr,
    LocalTinyStr
);
#[cfg(feature = "bytes")]
aliases!(
    bytes,
    HipBytes,
    SmallBytes,
    TinyBytes,
    LocalHipBytes,
    LocalSmallBytes,
    LocalTinyBytes
);
#[cfg(feature = "bstr")]
aliases!(
    bstr,
    HipBStr,
    SmallBStr,
    TinyBStr,
    LocalHipBStr,
    LocalSmallBStr,
    LocalTinyBStr
);
#[cfg(feature = "cstr")]
aliases!(
    cstr,
    HipCStr,
    SmallCStr,
    TinyCStr,
    LocalHipCStr,
    LocalSmallCStr,
    LocalTinyCStr
);
#[cfg(feature = "osstr")]
aliases!(
    os_string,
    HipOsStr,
    SmallOsStr,
    TinyOsStr,
    LocalHipOsStr,
    LocalSmallOsStr,
    LocalTinyOsStr
);
#[cfg(feature = "path")]
aliases!(
    path,
    HipPath,
    SmallPath,
    TinyPath,
    LocalHipPath,
    LocalSmallPath,
    LocalTinyPath
);
