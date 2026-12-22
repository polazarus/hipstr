//! Thin heap buffers: the elements follow the header in one allocation.

#![allow(
    clippy::redundant_pub_crate,
    reason = "crate-internal items are marked `pub(crate)`, not `pub`"
)]

use alloc::fmt;

#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
mod base;

#[cfg(any(feature = "hip", feature = "small", feature = "tiny"))]
pub(crate) use base::Base;
#[cfg(any(feature = "small", feature = "tiny"))]
pub(crate) use base::copy_slice;

#[derive(Clone, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub struct TryReserveError(pub(crate) TryReserveErrorKind);

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TryReserveErrorKind {
    CapacityOverflow,
    AllocError { layout: core::alloc::Layout },
}

impl TryReserveError {
    /// Converts into std's error, whose constructors are unstable.
    pub(crate) fn into_std(self) -> alloc::collections::TryReserveError {
        let overflow = || {
            alloc::vec::Vec::<u8>::new()
                .try_reserve(usize::MAX)
                .expect_err("always overflows")
        };
        match self.0 {
            TryReserveErrorKind::CapacityOverflow => overflow(),
            // retry the same size through `Vec` to get an allocation error
            TryReserveErrorKind::AllocError { layout } => alloc::vec::Vec::<u8>::new()
                .try_reserve_exact(layout.size())
                .err()
                .unwrap_or_else(overflow),
        }
    }
}

impl fmt::Display for TryReserveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            TryReserveErrorKind::CapacityOverflow => write!(f, "capacity overflow"),
            TryReserveErrorKind::AllocError { layout } => {
                write!(f, "allocation error: layout {layout:?}")
            }
        }
    }
}

pub(crate) fn unwrap_or_oom<T>(result: Result<T, TryReserveError>) -> T {
    match result {
        Ok(value) => value,
        Err(e) => oom(&e),
    }
}

/// Panics, or aborts on an allocation error (not testable: excluded from
/// coverage).
#[cold]
#[track_caller]
#[cfg_attr(coverage_nightly, coverage(off))]
fn oom(e: &TryReserveError) -> ! {
    match e.0 {
        TryReserveErrorKind::CapacityOverflow => panic!("capacity overflow"),
        TryReserveErrorKind::AllocError { layout } => alloc::alloc::handle_alloc_error(layout),
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use alloc::string::ToString;

    use super::*;

    #[test]
    fn display() {
        let overflow = TryReserveError(TryReserveErrorKind::CapacityOverflow);
        assert_eq!(overflow.to_string(), "capacity overflow");
        let std_e = alloc::vec::Vec::<u8>::new()
            .try_reserve(usize::MAX)
            .unwrap_err();
        assert_eq!(overflow.into_std(), std_e);
    }

    #[test]
    #[should_panic(expected = "capacity overflow")]
    fn unwrap_overflow() {
        unwrap_or_oom::<()>(Err(TryReserveError(TryReserveErrorKind::CapacityOverflow)));
    }
}
