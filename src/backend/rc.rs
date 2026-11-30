//! Non-atomic reference counting backend.

use core::cell::Cell;
use core::panic::RefUnwindSafe;

use const_default::ConstDefault;

use super::CounterOps;
use super::UpdateResult;

/// Non-atomic (thread-unsafe) counter.
#[repr(transparent)]
pub struct Count(pub(crate) Cell<usize>);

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
    #[allow(clippy::declare_interior_mutable_const)]
    const DEFAULT: Self = Self(Cell::new(0));
}

impl RefUnwindSafe for Count {}
