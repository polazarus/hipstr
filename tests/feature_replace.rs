//! `replace`/`replacen` keep returning the value's own type regardless of the
//! `hip` feature (no feature-unification type change via `Deref`).

#![cfg(feature = "str")]

#[cfg(feature = "small")]
#[test]
fn small_replace_returns_small() {
    use hipstr::SmallStr;

    let s: SmallStr = SmallStr::from("hello old old").replace("old", "new");
    assert_eq!(s, "hello new new");
    let s: SmallStr = SmallStr::from("aaa").replacen('a', "b", 2);
    assert_eq!(s, "bba");
}

#[cfg(feature = "tiny")]
#[test]
fn tiny_replace_returns_tiny() {
    use hipstr::TinyStr;

    let s: TinyStr = TinyStr::from("hello old old").replace("old", "new");
    assert_eq!(s, "hello new new");
    let s: TinyStr = TinyStr::from("aaa").replacen(|c| c == 'a', "b", 2);
    assert_eq!(s, "bba");
}
