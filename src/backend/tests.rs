use super::*;

#[test]
fn counters_overflow() {
    let rc = Count(core::cell::Cell::new(usize::MAX - 1));
    assert!(matches!(rc.incr(), UpdateResult::Overflow));
    #[cfg(all(target_has_atomic = "ptr", not(loom)))]
    {
        let arc = AtomicCount(core::sync::atomic::AtomicUsize::new(usize::MAX - 1));
        assert!(matches!(arc.incr(), UpdateResult::Overflow));
        let arc = AtomicCount(core::sync::atomic::AtomicUsize::new(0));
        assert!(matches!(arc.incr(), UpdateResult::Done));
        // past the threshold, the increment is undone
        let max = isize::MAX as usize;
        let arc = AtomicCount(core::sync::atomic::AtomicUsize::new(max));
        assert!(matches!(arc.incr(), UpdateResult::Overflow));
        assert_eq!(arc.0.load(core::sync::atomic::Ordering::Relaxed), max);
        let arc = AtomicCount(core::sync::atomic::AtomicUsize::new(max - 1));
        assert!(matches!(arc.incr(), UpdateResult::Done));
    }
}
