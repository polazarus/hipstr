//! Backend traits for smart pointers and the built-in implementations.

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
pub use arc::*;
pub use rc::Count;
pub use unique::One;

use self::seal::Sealed;

/// Thread-safe backend: atomic reference counting (like `std::sync::Arc`).
#[cfg(target_has_atomic = "ptr")]
pub type Arc = BackendImpl<AtomicCount, true>;

/// Thread-local backend: non-atomic reference counting (like `std::rc::Rc`);
/// its values are neither `Send` nor `Sync`.
pub type Rc = BackendImpl<Count, true>;

/// Unique backend: no sharing, clones copy (values are `Send` and `Sync`).
pub type Unique = BackendImpl<One, false>;

/// Sealed marker trait for allocated backend.
pub trait Backend: Sealed + 'static {
    /// The counter type.
    type Counter: Counter;

    /// Whether to panic when the counter overflows.
    const PANIC_ON_OVERFLOW: bool;
}

/// Actual backend configuration type.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct BackendImpl<C: Counter, const PANIC_ON_OVERFLOW: bool>(PhantomData<C>);

impl<C: Counter, const PANIC_ON_OVERFLOW: bool> Backend for BackendImpl<C, PANIC_ON_OVERFLOW> {
    type Counter = C;

    const PANIC_ON_OVERFLOW: bool = PANIC_ON_OVERFLOW;
}

impl<C: Counter, const PANIC_ON_OVERFLOW: bool> Sealed for BackendImpl<C, PANIC_ON_OVERFLOW> {}

/// Initial value of a vector header prefix, such as a fresh counter.
///
/// Deliberately not `const`: loom's atomics cannot be built in a const context.
pub trait InitPrefix {
    /// The initial value (for a counter: a single owner).
    fn init() -> Self;
}

/// Counter update result.
#[must_use]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UpdateResult {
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
pub unsafe trait Counter: CounterOps + InitPrefix + 'static {}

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
    /// In case of atomics, the [`Ordering::Release`] semantics is expected on the write.
    ///
    /// [`Ordering::Release`]: core::sync::atomic::Ordering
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

unsafe impl<T: CounterOps + InitPrefix + 'static> Counter for T {}
