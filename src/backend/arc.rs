//! Atomic (thread-safe) reference counting backend.

#![allow(
    clippy::redundant_pub_crate,
    reason = "crate-internal items are marked `pub(crate)`, not `pub`"
)]

#[cfg(not(all(loom, feature = "loom")))]
use core::sync::atomic::{AtomicUsize, Ordering, fence};

#[cfg(not(all(loom, feature = "loom")))]
use const_default::ConstDefault;
#[cfg(all(loom, feature = "loom"))]
use loom::sync::atomic::{AtomicUsize, Ordering, fence};

use super::{CounterOps, UpdateResult};

/// Atomic (thread-safe) counter.
#[repr(transparent)]
pub(crate) struct AtomicCount(pub(crate) AtomicUsize);

// SAFETY: the `std::sync::Arc` protocol: relaxed increments, release
// decrements with an acquire fence on the last one, and an acquire fence
// before reporting uniqueness
unsafe impl CounterOps for AtomicCount {
    #[inline]
    fn decr(&self) -> UpdateResult {
        let old_value = self.0.fetch_sub(1, Ordering::Release);
        if old_value == 0 {
            fence(Ordering::Acquire);
            UpdateResult::Overflow
        } else {
            UpdateResult::Done
        }
    }

    #[inline]
    fn incr(&self) -> UpdateResult {
        // as std's `Arc`: a new reference is made from an existing one, so
        // no synchronization is needed; past the threshold the increment is
        // undone (the count stays far below `usize::MAX`, even with many
        // threads racing past it)
        let old = self.0.fetch_add(1, Ordering::Relaxed);
        if old >= isize::MAX as usize {
            self.0.fetch_sub(1, Ordering::Relaxed);
            UpdateResult::Overflow
        } else {
            UpdateResult::Done
        }
    }

    #[inline]
    fn is_unique(&self) -> bool {
        if self.0.load(Ordering::Relaxed) == 0 {
            fence(Ordering::Acquire);
            true
        } else {
            false
        }
    }
}

impl super::InitPrefix for AtomicCount {
    #[inline]
    fn init() -> Self {
        Self(AtomicUsize::new(0))
    }
}

#[cfg(not(all(loom, feature = "loom")))]
impl ConstDefault for AtomicCount {
    const DEFAULT: Self = Self(AtomicUsize::new(0));
}
