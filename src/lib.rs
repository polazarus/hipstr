//! Yet another **string type** for Rust 🦀
//!
//! * no copy and `const` **literal wrapping**
//! * no alloc **small strings** (_23 bytes_ on 64-bit platform)
//! * no copy **owned slices**
//! * a niche: `Option<HipStr>` and `HipStr` have the same size
//! * **zero dependency**, except for optional `serde` support
//!
//! Also byte strings, OS strings, paths, too!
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
//! let greetings = HipStr::from(format!("Hello {}", user));
//! let user = greetings.slice(6..); // no copy
//! drop(greetings); // the slice is _owned_, it exists even if greetings disappear
//!
//! let chars = user.chars().count(); // "inherits" `&str` methods
//! ```
//!
//! # Three Representations
//!
//! Each type has three distinct representations:
//!
//! - Borrowed slice
//! - Inline sequence (up to [`HipByt::inline_capacity()`])
//! - Shared reference (cheaply clonable) _and slice_ (sliceable)
//!
//! The shared reference can be thread-safe or not, depending on the backend.
//!
//! ## ⚠️ Warning!
//!
//! The used representation of the empty string is **unspecified** and may change between patch versions!
//! It may be _borrowed_ or _inlined_ but will never be allocated.
//!
//! # Two Backends
//!
//! The crate provides two backends:
//!
//! - `ThreadSafe` (atomic reference counting),
//! - `Local` (reference counting).
//!
//! The crate root also provides some convenience type aliases:
//!
//! - `hipstr::HipByt` and `hipstr::HipStr` that set `B` to `ThreadSafe`,
//! - `hipstr::LocalHipByt` and `hipstr::LocalHipStr` that set `B` to `Local`.
//!
//! # Platform Support
//!
//! This crate is only supported on platforms where:
//!
//! - pointers have the same memory size as `usize`,
//! - pointer alignment requirement is strictly greater than **2**.
//!
//! For now, most common architectures are like that. However, `hipstr` will not
//! work on new and future architectures relying on large tagged pointers
//! (e.g. CHERI 128-bit pointers).
//!
//! # Features
//!
//! * `std` (default): uses `std` rather than `core` and `alloc`, and also provides more trait implementations (for comparison, conversions, and errors)
//! * `serde`: provides serialization/deserialization support with `serde` crate
//! * `unstable`: exposes internal `Backend` trait that may change at any moment

#![cfg_attr(miri, feature(strict_provenance))]
#![cfg_attr(miri, feature(exposed_provenance))]
#![cfg_attr(coverage_nightly, feature(coverage_attribute))]
#![cfg_attr(not(feature = "std"), no_std)]
#![warn(clippy::pedantic, clippy::nursery, clippy::cargo)]
#![warn(unsafe_op_in_unsafe_fn)]

pub(crate) extern crate alloc;
pub(crate) mod backend;
pub mod bytes;
pub(crate) mod macros;
mod raw;
pub mod string;

#[cfg(feature = "std")]
pub mod os_string;
#[cfg(feature = "std")]
pub mod path;

pub use backend::{Backend, Local, ThreadSafe};

/// Thread-safe shared byte sequence.
pub type HipByt<'borrow> = bytes::HipByt<'borrow, ThreadSafe>;

/// Thread-safe shared string.
pub type HipStr<'borrow> = string::HipStr<'borrow, ThreadSafe>;

/// Thread-safe shared string.
#[cfg(feature = "std")]
pub type HipOsStr<'borrow> = os_string::HipOsStr<'borrow, ThreadSafe>;

/// Thread-safe shared string.
#[cfg(feature = "std")]
pub type HipPath<'borrow> = path::HipPath<'borrow, ThreadSafe>;

/// Thread-local byte sequence.
pub type LocalHipByt<'borrow> = bytes::HipByt<'borrow, Local>;

/// Thread-local string.
pub type LocalHipStr<'borrow> = string::HipStr<'borrow, Local>;

/// Thread-local byte sequence.
#[cfg(feature = "std")]
pub type LocalHipOsStr<'borrow> = os_string::HipOsStr<'borrow, Local>;

/// Thread-local byte sequence.
#[cfg(feature = "std")]
pub type LocalHipPath<'borrow> = path::HipPath<'borrow, Local>;

/// Values with the `Local` backend are not `Send`: a clone sent to another
/// thread would race on the reference count
/// ([#54](https://github.com/polazarus/hipstr/pull/54)).
///
/// ```compile_fail
/// fn is_send<T: Send>() {}
/// is_send::<hipstr::LocalHipByt<'static>>();
/// ```
///
/// ```compile_fail
/// fn is_send<T: Send>() {}
/// is_send::<hipstr::LocalHipStr<'static>>();
/// ```
///
/// ```compile_fail
/// fn is_send<T: Send>() {}
/// is_send::<hipstr::LocalHipOsStr<'static>>();
/// ```
///
/// ```compile_fail
/// fn is_send<T: Send>() {}
/// is_send::<hipstr::LocalHipPath<'static>>();
/// ```
#[cfg(doctest)]
pub struct LocalIsNotSend;

#[cfg(test)]
mod thread_safety {
    fn is_send_sync<T: Send + Sync>() {}

    #[test]
    fn thread_safe_values_are_send_and_sync() {
        is_send_sync::<crate::HipByt<'static>>();
        is_send_sync::<crate::HipStr<'static>>();
        #[cfg(feature = "std")]
        is_send_sync::<crate::HipOsStr<'static>>();
        #[cfg(feature = "std")]
        is_send_sync::<crate::HipPath<'static>>();
    }
}
