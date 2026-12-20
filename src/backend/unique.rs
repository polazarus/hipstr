//! Unique backend: a zero-sized counter that never shares.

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
