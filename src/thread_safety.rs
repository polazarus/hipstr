//! Thread-safety guarantees, checked at compile time.
//!
//! Values with the thread-local `Rc` backend (`Local*` aliases) keep their
//! reference count in a `Cell`: they must be neither `Send` nor `Sync`, or a
//! clone could be sent to another thread and race on the count (the soundness
//! bug fixed in 0.8.1, #54). Each block below must fail to compile:
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalHipStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalHipStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalSmallStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalSmallStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalTinyStr>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalTinyStr>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalHipBytes<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalHipBytes<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalSmallBytes<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalSmallBytes<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalTinyBytes>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalTinyBytes>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalHipCStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalHipCStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalSmallCStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalSmallCStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalTinyCStr>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalTinyCStr>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalHipOsStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalHipOsStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalSmallOsStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalSmallOsStr<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalTinyOsStr>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalTinyOsStr>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalHipPath<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalHipPath<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalSmallPath<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalSmallPath<'static>>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Send>() {}
//! check::<hipstr::LocalTinyPath>();
//! ```
//!
//! ```compile_fail,E0277
//! fn check<T: Sync>() {}
//! check::<hipstr::LocalTinyPath>();
//! ```
//!
//! The thread-safe (`Arc`) and unique backends are `Send` and `Sync` (see the
//! unit test below).
//!
//! The `bstr` aliases only exist with the `bstr` feature:
#![cfg_attr(
    feature = "bstr",
    doc = r#"
```compile_fail,E0277
fn check<T: Send>() {}
check::<hipstr::LocalHipBStr<'static>>();
```

```compile_fail,E0277
fn check<T: Sync>() {}
check::<hipstr::LocalHipBStr<'static>>();
```

```compile_fail,E0277
fn check<T: Send>() {}
check::<hipstr::LocalSmallBStr<'static>>();
```

```compile_fail,E0277
fn check<T: Sync>() {}
check::<hipstr::LocalSmallBStr<'static>>();
```

```compile_fail,E0277
fn check<T: Send>() {}
check::<hipstr::LocalTinyBStr>();
```

```compile_fail,E0277
fn check<T: Sync>() {}
check::<hipstr::LocalTinyBStr>();
```
"#
)]

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use crate::backend::{Arc, Unique};
    use crate::{bytes, cstr, os_string, path, str};

    const fn send_sync<T: Send + Sync>() {}

    #[test]
    fn shared_and_unique_backends_are_send_and_sync() {
        send_sync::<str::HipStr<'static, Arc>>();
        send_sync::<str::SmallStr<'static, Arc>>();
        send_sync::<str::TinyStr<Arc>>();
        send_sync::<bytes::HipBytes<'static, Arc>>();
        send_sync::<bytes::SmallBytes<'static, Arc>>();
        send_sync::<bytes::TinyBytes<Arc>>();
        send_sync::<str::HipStr<'static, Unique>>();
        send_sync::<str::SmallStr<'static, Unique>>();
        send_sync::<str::TinyStr<Unique>>();
        send_sync::<bytes::TinyBytes<Unique>>();
        send_sync::<cstr::HipCStr<'static, Arc>>();
        send_sync::<cstr::SmallCStr<'static, Arc>>();
        send_sync::<cstr::TinyCStr<Arc>>();
        send_sync::<os_string::HipOsStr<'static, Arc>>();
        send_sync::<os_string::SmallOsStr<'static, Arc>>();
        send_sync::<os_string::TinyOsStr<Arc>>();
        send_sync::<path::HipPath<'static, Arc>>();
        send_sync::<path::SmallPath<'static, Arc>>();
        send_sync::<path::TinyPath<Arc>>();
        send_sync::<cstr::HipCStr<'static, Unique>>();
        send_sync::<os_string::HipOsStr<'static, Unique>>();
        send_sync::<path::HipPath<'static, Unique>>();
        #[cfg(feature = "bstr")]
        {
            use crate::bstr;
            send_sync::<bstr::HipBStr<'static, Arc>>();
            send_sync::<bstr::SmallBStr<'static, Arc>>();
            send_sync::<bstr::TinyBStr<Arc>>();
            send_sync::<bstr::HipBStr<'static, Unique>>();
        }
    }
}
