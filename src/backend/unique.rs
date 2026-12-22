//! Unique backend: a zero-sized counter that never shares.

#![allow(
    clippy::redundant_pub_crate,
    reason = "crate-internal items are marked `pub(crate)`, not `pub`"
)]

use const_default::ConstDefault;

use super::{CounterOps, Sealed, UpdateResult};
use crate::common::ZeroUsize;

/// Fake counter for unique smart pointers.
#[repr(transparent)]
pub(crate) struct One(ZeroUsize);

impl super::InitPrefix for One {
    #[inline]
    fn init() -> Self {
        Self::DEFAULT
    }
}

impl ConstDefault for One {
    const DEFAULT: Self = Self(ZeroUsize::DEFAULT);
}

impl Sealed for One {}

// SAFETY: the only handle: it never shares (`incr` fails, so clones copy),
// is always unique, and the one decrement releases it
unsafe impl CounterOps for One {
    #[inline]
    fn incr(&self) -> UpdateResult {
        UpdateResult::Overflow
    }
    #[inline]
    fn decr(&self) -> UpdateResult {
        UpdateResult::Overflow
    }

    #[inline]
    fn is_unique(&self) -> bool {
        true
    }
}
