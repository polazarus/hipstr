//! Non-atomic reference counting backend.

#![allow(
    clippy::redundant_pub_crate,
    reason = "crate-internal items are marked `pub(crate)`, not `pub`"
)]

use core::cell::Cell;
use core::panic::RefUnwindSafe;

use const_default::ConstDefault;

use super::{CounterOps, UpdateResult};

/// Non-atomic (thread-unsafe) counter.
#[repr(transparent)]
pub(crate) struct Count(pub(crate) Cell<usize>);

// SAFETY: a plain count in a `Cell`: it is not `Sync`, so only one thread
// ever updates it, and every update is checked for overflow
unsafe impl CounterOps for Count {
    #[inline]
    fn incr(&self) -> UpdateResult {
        self.0
            .get()
            .checked_add(1)
            .map_or(UpdateResult::Overflow, |new| {
                if new == usize::MAX {
                    return UpdateResult::Overflow;
                }
                self.0.set(new);
                UpdateResult::Done
            })
    }

    #[inline]
    fn decr(&self) -> UpdateResult {
        self.0
            .get()
            .checked_sub(1)
            .map_or(UpdateResult::Overflow, |new| {
                self.0.set(new);
                UpdateResult::Done
            })
    }

    #[inline]
    fn is_unique(&self) -> bool {
        self.0.get() == 0
    }
}

impl super::InitPrefix for Count {
    #[inline]
    fn init() -> Self {
        Self(Cell::new(0))
    }
}

impl ConstDefault for Count {
    const DEFAULT: Self = Self(Cell::new(0));
}

impl RefUnwindSafe for Count {}
