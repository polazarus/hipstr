//! Backends: how the heap buffer of a value is counted, and shared.
//!
//! | Alias      | Counting   | `Send + Sync` | Clone of a heap value |
//! |------------|------------|---------------|-----------------------|
//! | [`Arc`]    | atomic     | yes           | shares the buffer     |
//! | [`Rc`]     | non-atomic | no            | shares the buffer     |
//! | [`Unique`] | none       | yes           | copies the buffer     |
//!
//! [`Arc`] is what the crate-root aliases use ([`HipStr`], …);
//! the `Local*` aliases use [`Rc`], and each family module has backend-generic
//! aliases, e.g. [`str::HipStr<'a, B>`][str::HipStr].
//!
//! The backend is part of the value's type.
//! [`Hip::convert`] changes it, keeping a uniquely owned
//! buffer (the counter is rewritten in place) and copying a shared one (see
//! the [`convert`](crate::convert) module).
//!
//! [`Backend`] is sealed: the three aliases above are the only backends, and
//! no implementation outside this crate is possible.
//!
//! # Examples
//!
//! ```
//! use hipstr::{HipStr, LocalHipStr, Unique};
//!
//! // `Arc`: clones share the buffer.
//! let s = HipStr::from("a string that does not fit inline, on the heap");
//! let ptr = s.as_ptr();
//! assert_eq!(s.clone().as_ptr(), ptr);
//!
//! // `Rc`: the same sharing, without atomics; its values are then neither
//! // `Send` nor `Sync`.
//! let local: LocalHipStr<'_> = s.convert();
//! assert_eq!(local.as_ptr(), ptr);
//!
//! // `Unique`: no counter at all; clones copy.
//! let unique: hipstr::str::HipStr<'static, Unique> =
//!     hipstr::str::HipStr::from("a string that does not fit inline, on the heap");
//! let copy = unique.clone();
//! assert_ne!(copy.as_ptr(), unique.as_ptr());
//!
//! // Only the thread-safe backends are `Send + Sync`.
//! fn assert_send_sync<T: Send + Sync>() {}
//! assert_send_sync::<HipStr<'static>>();
//! assert_send_sync::<hipstr::str::HipStr<'static, Unique>>();
//! ```
//!

#![doc = hip_str!()]
#![doc = hip_convert!()]
#![doc = str_hip!("str::HipStr")]
#![allow(
    private_bounds,
    reason = "the operations are behind crate-private traits, kept out of the documented API"
)]

use core::marker::PhantomData;

#[cfg(target_has_atomic = "ptr")]
mod arc;
mod rc;
mod unique;

mod seal {
    /// Sealed trait for internal use.
    pub trait Sealed {}
}

#[cfg(test)]
pub(crate) mod tests;

#[cfg(target_has_atomic = "ptr")]
pub(crate) use arc::*;
pub(crate) use rc::Count;
pub(crate) use unique::One;

use self::seal::Sealed;

/// Thread-safe backend: atomic reference counting (like `std::sync::Arc`).
#[cfg(target_has_atomic = "ptr")]
#[repr(transparent)]
pub struct Arc(PhantomData<AtomicCount>);

/// Thread-local backend: non-atomic reference counting (like `std::rc::Rc`);
/// its values are neither `Send` nor `Sync`.
#[repr(transparent)]
pub struct Rc(PhantomData<Count>);

/// Unique backend: no sharing, clones copy (values are `Send` and `Sync`).
#[repr(transparent)]
pub struct Unique(PhantomData<One>);

/// Sealed marker trait for allocated backend.
///
/// The counter details are crate-internal, so the public API only names this
/// marker (the three marker types above are the only implementors).
///
/// The internal operations cannot be reached from outside the crate:
///
/// ```compile_fail,E0624
/// use hipstr::Backend;
/// fn panics<B: Backend>() -> bool {
///     B::PANIC_ON_OVERFLOW
/// }
/// ```
///
/// ```compile_fail,E0603
/// use hipstr::backend::Counter;
/// ```
///
/// ```compile_fail,E0432
/// use hipstr::backend::BackendImpl;
/// ```
///
/// ```compile_fail,E0603
/// use hipstr::backend::{InitPrefix, UpdateResult};
/// ```
pub trait Backend: Sealed + BackendOps + 'static {}

/// The operations and configuration of a backend (crate-internal).
pub(crate) trait BackendOps {
    /// The counter type.
    type Counter: Counter;

    /// Whether to panic when the counter overflows (otherwise the clone that
    /// would overflow copies the value instead, as the `Unique` backend does).
    const PANIC_ON_OVERFLOW: bool;
}

#[cfg(target_has_atomic = "ptr")]
impl BackendOps for Arc {
    type Counter = AtomicCount;

    const PANIC_ON_OVERFLOW: bool = true;
}

impl BackendOps for Rc {
    type Counter = Count;

    const PANIC_ON_OVERFLOW: bool = true;
}

impl BackendOps for Unique {
    type Counter = One;

    const PANIC_ON_OVERFLOW: bool = false;
}

#[cfg(target_has_atomic = "ptr")]
impl Backend for Arc {}

impl Backend for Rc {}

impl Backend for Unique {}

#[cfg(target_has_atomic = "ptr")]
impl Sealed for Arc {}

impl Sealed for Rc {}

impl Sealed for Unique {}

/// Initial value of a vector header prefix, such as a fresh counter.
///
/// Deliberately not `const`: loom's atomics cannot be built in a const context.
///
/// It exists for [`Counter`], which is sealed: implementing it for another
/// type has no use.
pub(crate) trait InitPrefix {
    /// The initial value (for a counter: a single owner).
    fn init() -> Self;
}

/// Counter update result.
#[must_use]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum UpdateResult {
    /// The update was successful.
    Done,
    /// No update was performed because the counter has already reached a boundary.
    Overflow,
}

/// Marker for a reference counter.
///
/// Sealed by `CounterOps`, its crate-private supertrait, which holds the
/// operations: nothing but the marker appears in the API, and the trait cannot
/// be implemented outside this crate.
///
/// # Safety
///
/// The contract is the one on `CounterOps`: a counter that reports its state
/// wrongly causes undefined behaviour in the smart pointers built on it.
pub(crate) unsafe trait Counter: CounterOps + InitPrefix + 'static {}

/// The operations of a [`Counter`] (crate-internal: the marker is what the
/// public API names).
///
/// # Safety
///
/// Implementors must ensure the counter behaves correctly according to the
/// semantics described in each method's documentation, and that the state it
/// reports reflects reality; failure to do so may cause undefined behaviour in
/// the smart pointers that rely on it.
pub(crate) unsafe trait CounterOps {
    /// Tries to increment the counter.
    ///
    /// In case of atomics, [`Ordering::Relaxed`] is sufficient for the
    /// increment of an existing reference (the pattern of `std::sync::Arc`).
    ///
    /// [`Ordering::Relaxed`]: core::sync::atomic::Ordering
    fn incr(&self) -> UpdateResult;

    /// Tries to decrement the counter.
    ///
    /// In case of atomics, the [`Ordering::Release`] semantics is expected on the write.
    ///
    /// [`Ordering::Release`]: core::sync::atomic::Ordering
    fn decr(&self) -> UpdateResult;

    /// Checks if the counter is at one.
    ///
    /// In case of atomics, the [`Ordering::Acquire`] semantics is expected.
    ///
    /// [`Ordering::Acquire`]: core::sync::atomic::Ordering
    fn is_unique(&self) -> bool;
}

// SAFETY: `Counter` adds no requirement to `CounterOps`, which is unsafe to
// implement itself
unsafe impl<T: CounterOps + InitPrefix + 'static> Counter for T {}
