//! Paths: [`HipPath`], [`SmallPath`], [`TinyPath`].
//!
//! A path is an OS string read as a sequence of components: the API mirrors
//! `PathBuf` (`push`, `pop`, `set_file_name`, `set_extension`, `add_extension`)
//! and the values dereference to `Path`. The edits are made on the bytes
//! directly on Unix, and through a `PathBuf` elsewhere; `pop` shrinks the view
//! without copying, even on a borrowed value. Conversions with the OS strings
//! and the strings keep the storage (`into_os_str`, `into_str`).
//!
//! The three sizes trade the same things as the string ones (see the
//! [three sizes](crate#three-sizes) table). The aliases here are generic over
//! the [backend](crate::backend); [`HipPath`][crate::HipPath] at the crate root
//! is the thread-safe `Arc` one.
//!
//! The `path` feature implies `osstr`, which implies `std`: paths need the
//! platform's OS string encoding. `mutate` returns a [`HipMut`] guard that
//! edits the path in place. Values that never allocate are in
//! [`inline`](crate::inline), as [`InlinePath`](crate::InlinePath).
//!
//! # Examples
//!
//! ```
//! use std::path::Path;
//!
//! use hipstr::HipPath;
//!
//! // A borrowed path: `pop` shrinks it without copying.
//! let mut p = HipPath::borrowed("/usr/local/bin");
//! assert!(p.pop());
//! assert!(p.is_borrowed()); // still the same borrowed bytes
//! assert_eq!(p, Path::new("/usr/local"));
//!
//! // `push` and `set_extension` edit the path like `PathBuf` does.
//! p.push("cargo");
//! assert_eq!(p, Path::new("/usr/local/cargo"));
//!
//! let mut file = HipPath::from(String::from("/tmp/report.md"));
//! assert!(file.set_extension("txt"));
//! assert_eq!(file, Path::new("/tmp/report.txt"));
//! ```
//!
#![doc = path_hip!()]
#![doc = path_small!()]
#![doc = path_tiny!()]
#![doc = hip_path!("crate::HipPath")]

use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::string::String;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

use super::enc::{self, Str};
use super::family::impl_std_glue;
use super::hip::Hip;
pub use crate::hip_mut::HipMut;

/// `serde` helpers.
#[cfg(feature = "serde")]
pub mod serde {
    #[cfg(test)]
    use ::serde::Deserialize;

    pub use crate::serde_impl::path::borrow_deserialize;

    #[cfg(test)]
    mod tests;
}

#[cfg(test)]
mod tests;

super::generic_aliases!(enc::Path, HipPath, SmallPath, TinyPath, "path");

impl_std_glue!(enc::Path, Path, PathBuf);

impl<'a, R: crate::repr::ReprOps<'a>> AsRef<OsStr> for Hip<enc::Path, R> {
    #[inline]
    fn as_ref(&self) -> &OsStr {
        self.as_os_str()
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&OsStr> for Hip<enc::Path, R> {
    #[inline]
    fn from(value: &OsStr) -> Self {
        Self::from_inner(Path::new(value))
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<OsString> for Hip<enc::Path, R> {
    /// Adopts the buffer when it does not fit inline for the 3-word types;
    /// the 2- and 1-word types copy it into their own buffer.
    #[inline]
    fn from(value: OsString) -> Self {
        Self::from_owned(value.into())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<String> for Hip<enc::Path, R> {
    /// Adopts the buffer when it does not fit inline for the 3-word types;
    /// the 2- and 1-word types copy it into their own buffer.
    #[inline]
    fn from(value: String) -> Self {
        Self::from_owned(value.into())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Box<str>> for Hip<enc::Path, R> {
    #[inline]
    fn from(value: Box<str>) -> Self {
        Self::from(String::from(value))
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Cow<'a, str>> for Hip<enc::Path, R> {
    /// Borrows `Cow::Borrowed` (copies if the representation cannot borrow).
    #[inline]
    fn from(value: Cow<'a, str>) -> Self {
        match value {
            Cow::Borrowed(s) => Self::from_inner_borrowed(Path::new(s)),
            Cow::Owned(s) => Self::from(s),
        }
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Cow<'a, OsStr>> for Hip<enc::Path, R> {
    /// Borrows `Cow::Borrowed` (copies if the representation cannot borrow).
    #[inline]
    fn from(value: Cow<'a, OsStr>) -> Self {
        match value {
            Cow::Borrowed(s) => Self::from_inner_borrowed(Path::new(s)),
            Cow::Owned(s) => Self::from(s),
        }
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<Str, R>> for PathBuf {
    /// Converts through `String::from`, copying unless the value uniquely owns
    /// an adopted buffer.
    #[inline]
    fn from(value: Hip<Str, R>) -> Self {
        Self::from(String::from(value))
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<enc::OsStr, R>> for PathBuf {
    /// Converts through `into_os_string`, copying unless the value uniquely
    /// owns an adopted buffer.
    #[inline]
    fn from(value: Hip<enc::OsStr, R>) -> Self {
        Self::from(value.into_os_string())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<Hip<enc::Path, R>> for OsString {
    /// O(1) when the value uniquely owns an adopted buffer.
    #[inline]
    fn from(value: Hip<enc::Path, R>) -> Self {
        value.into_os_string()
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> Hip<enc::Path, R> {
    /// Yields a [`Path`] slice of the entire `HipPath`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let s = HipPath::from("foobar");
    ///
    /// assert_eq!(Path::new("foobar"), s.as_path());
    /// ```
    #[inline]
    #[must_use]
    pub fn as_path(&self) -> &Path {
        self.as_inner()
    }

    /// Yields an [`OsStr`] slice of the entire `HipPath`.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let s = HipPath::from("foobar");
    ///
    /// assert_eq!(Path::new("foobar"), s.as_os_str());
    /// ```
    #[inline]
    #[must_use]
    pub fn as_os_str(&self) -> &OsStr {
        self.as_path().as_os_str()
    }

    /// Converts into a `PathBuf`, in O(1) when the value uniquely owns an
    /// adopted buffer, by copying otherwise.
    #[inline]
    #[must_use]
    pub fn into_path_buf(self) -> PathBuf {
        self.into_owned_std()
    }

    /// Extends the path with `path` (see `PathBuf::push`: an absolute `path`
    /// replaces the current one).
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let mut p = HipPath::borrowed("/tmp");
    /// p.push("file.bk");
    /// assert_eq!(p, Path::new("/tmp/file.bk"));
    /// p.push("/etc");
    /// assert_eq!(p, Path::new("/etc"));
    /// ```
    ///
    /// On Unix, the path is edited in place (amortized O(`path.len()`), like
    /// `PathBuf::push`); elsewhere, through a `PathBuf`.
    pub fn push(&mut self, path: impl AsRef<Path>) {
        let path = path.as_ref();
        #[cfg(unix)]
        ops::push(self, path);
        #[cfg(not(unix))]
        self.with_std(|p| p.push(path));
    }

    /// Truncates to the parent (see `PathBuf::pop`), without copying a
    /// borrowed or shared value (except a shared 1-word value or a heap value
    /// that fits inline after the operation, which is copied inline).
    ///
    /// Returns `false` and does nothing if there is no parent.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let mut p = HipPath::borrowed("/spirited/away.rs");
    /// assert!(p.pop());
    /// assert_eq!(p, Path::new("/spirited"));
    /// assert!(p.is_borrowed());
    /// assert!(p.pop());
    /// assert!(!p.pop());
    /// assert_eq!(p, Path::new("/"));
    /// ```
    pub fn pop(&mut self) -> bool {
        ops::pop(self)
    }

    /// Replaces the file name (see `PathBuf::set_file_name`).
    ///
    /// On Unix, the path is edited in place; elsewhere, through a `PathBuf`.
    pub fn set_file_name(&mut self, file_name: impl AsRef<OsStr>) {
        let file_name = file_name.as_ref();
        #[cfg(unix)]
        ops::set_file_name(self, file_name);
        #[cfg(not(unix))]
        self.with_std(|p| p.set_file_name(file_name));
    }

    /// Replaces the extension (see `PathBuf::set_extension`).
    ///
    /// Returns `false` and does nothing if there is no file name.
    ///
    /// On Unix, the path is edited in place; elsewhere, through a `PathBuf`.
    ///
    /// # Panics
    ///
    /// Panics if the extension contains a path separator, like `PathBuf`.
    pub fn set_extension(&mut self, extension: impl AsRef<OsStr>) -> bool {
        let extension = extension.as_ref();
        validate_extension(extension);
        #[cfg(unix)]
        {
            ops::set_extension(self, extension)
        }
        #[cfg(not(unix))]
        {
            if self.as_path().file_name().is_none() {
                return false;
            }
            self.with_std(|p| p.set_extension(extension))
        }
    }

    /// Appends an extension (see `PathBuf::add_extension`).
    ///
    /// Returns `false` and does nothing if there is no file name.
    ///
    /// On Unix, the path is edited in place; elsewhere, through a `PathBuf`.
    ///
    /// # Panics
    ///
    /// Panics if the extension contains a path separator, like `PathBuf`.
    pub fn add_extension(&mut self, extension: impl AsRef<OsStr>) -> bool {
        let extension = extension.as_ref();
        validate_extension(extension);
        #[cfg(unix)]
        {
            ops::add_extension(self, extension)
        }
        #[cfg(not(unix))]
        {
            if self.as_path().file_name().is_none() {
                return false;
            }
            self.with_std(|p| p.add_extension(extension))
        }
    }

    /// Converts into a boxed path.
    #[inline]
    #[must_use]
    pub fn into_boxed_path(self) -> Box<Path> {
        self.into_path_buf().into_boxed_path()
    }

    /// Leaks the path, returning a mutable reference to it (see
    /// `PathBuf::leak`).
    #[inline]
    #[must_use]
    pub fn leak<'b>(self) -> &'b mut Path {
        self.into_path_buf().leak()
    }

    /// Converts into an `OsString` (see [`into_path_buf`](Self::into_path_buf)).
    #[inline]
    #[must_use]
    pub fn into_os_string(self) -> OsString {
        self.into_path_buf().into_os_string()
    }

    /// Converts a `HipPath` into a `HipOsStr`.
    ///
    /// It consumes the `HipPath` without copying the content.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::ffi::OsStr;
    /// let s = HipPath::from("hello");
    /// let b = s.into_os_str();
    ///
    /// assert_eq!(b, OsStr::new("hello"));
    /// ```
    #[inline]
    #[must_use]
    pub const fn into_os_str(self) -> Hip<enc::OsStr, R> {
        // SAFETY: same encoding of bytes
        unsafe { Hip::from_repr(self.into_repr()) }
    }

    /// Returns the borrowed slice if this `Path` is actually borrowed, `None`
    /// otherwise.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let abc: &'static Path = Path::new("abc");
    /// let s = HipPath::borrowed(abc);
    /// let c: Option<&'static Path> = s.as_borrowed();
    /// assert_eq!(c, Some(abc));
    /// assert!(std::ptr::eq(abc, c.unwrap()));
    ///
    /// let s2 = HipPath::from(abc);
    /// assert!(s2.as_borrowed().is_none());
    /// ```
    #[inline]
    #[must_use]
    pub fn as_borrowed(&self) -> Option<&'a Path> {
        self.borrowed_inner()
    }

    /// Converts `self` into a path slice with the `'borrow` lifetime if this
    /// `HipPath` is backed by a borrow.
    ///
    /// # Errors
    ///
    /// Returns `Err(self)` if this `HipPath` is not borrowed.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let borrowed: &'static Path = "hipstr".as_ref();
    /// let s = HipPath::borrowed(borrowed);
    /// let c = s.into_borrowed();
    /// assert_eq!(c, Ok(borrowed));
    /// assert!(std::ptr::eq(borrowed, c.unwrap()));
    /// ```
    #[inline]
    pub fn into_borrowed(self) -> Result<&'a Path, Self> {
        self.borrowed_inner().map_or_else(|| Err(self), Ok)
    }

    /// The string slice, if the path is valid UTF-8 (see [`Path::to_str`]).
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// let p = HipPath::from("abc/d");
    /// assert_eq!(p.to_str(), Some("abc/d"));
    /// ```
    #[inline]
    #[must_use]
    pub fn to_str(&self) -> Option<&str> {
        self.as_path().to_str()
    }

    /// The path as a string, with invalid UTF-8 replaced by `U+FFFD` (see
    /// [`Path::to_string_lossy`]).
    ///
    /// Borrows the path when it is valid UTF-8: no copy, no allocation.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// use std::borrow::Cow;
    ///
    /// let p = HipPath::from("abc/d");
    /// assert!(matches!(p.to_string_lossy(), Cow::Borrowed("abc/d")));
    /// ```
    #[inline]
    #[must_use]
    pub fn to_string_lossy(&self) -> Cow<'_, str> {
        self.as_path().to_string_lossy()
    }

    /// Converts the `HipPath` into a `HipStr` if it contains valid Unicode data.
    ///
    /// # Errors
    ///
    /// Returns a [`ConvertError`](crate::ConvertError) with the original
    /// `HipPath` (`into_source`) and a [`Utf8Error`](core::str::Utf8Error)
    /// (`reason`) if it contains invalid Unicode data.
    ///
    /// # Examples
    ///
    /// ```
    /// # use hipstr::{HipStr,HipPath};
    /// let p = HipPath::from("foo");
    /// let s = p.into_str();
    /// assert_eq!(s, Ok(HipStr::from("foo")));
    /// ```
    #[cfg(feature = "str")]
    pub fn into_str(
        self,
    ) -> Result<Hip<Str, R>, crate::convert::ConvertError<Self, core::str::Utf8Error>> {
        if let Err(reason) = core::str::from_utf8(self.as_os_str().as_encoded_bytes()) {
            return Err(crate::convert::ConvertError::new(self, reason));
        }
        // SAFETY: checked UTF-8
        Ok(unsafe { Hip::from_repr(self.into_repr()) })
    }
}

#[cfg(feature = "str")]
impl<'a, R: crate::repr::ReprOps<'a>> TryFrom<Hip<enc::Path, R>> for String {
    type Error = crate::convert::ConvertError<Hip<enc::Path, R>, core::str::Utf8Error>;

    /// Checks UTF-8 and preserves the original path on failure.
    ///
    /// # Errors
    ///
    /// Returns a [`ConvertError`](crate::ConvertError) with the original
    /// `HipPath` (`into_source`) and a [`Utf8Error`](core::str::Utf8Error)
    /// (`reason`) if the bytes are not valid UTF-8.
    #[inline]
    fn try_from(value: Hip<enc::Path, R>) -> Result<Self, Self::Error> {
        value.into_str().map(Self::from)
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&String> for Hip<enc::Path, R> {
    /// Copies the value.
    #[inline]
    fn from(value: &String) -> Self {
        Self::from(value.as_str())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&OsString> for Hip<enc::Path, R> {
    /// Copies the value.
    #[inline]
    fn from(value: &OsString) -> Self {
        Self::from(value.as_os_str())
    }
}

impl<'a, R: crate::repr::ReprOps<'a>> From<&str> for Hip<enc::Path, R> {
    #[inline]
    fn from(value: &str) -> Self {
        Self::from_inner(Path::new(value))
    }
}

/// Panics like `PathBuf` when an extension contains a path separator.
fn validate_extension(extension: &OsStr) {
    assert!(
        !extension
            .as_encoded_bytes()
            .iter()
            .any(|&byte| is_path_sep(byte)),
        "extension cannot contain path separators: {}",
        extension.display(),
    );
}

/// Whether `byte` separates the components of a path on this platform.
#[cfg(windows)]
#[inline]
const fn is_path_sep(byte: u8) -> bool {
    byte == b'/' || byte == b'\\'
}

/// Whether `byte` separates the components of a path on this platform.
#[cfg(not(windows))]
#[inline]
const fn is_path_sep(byte: u8) -> bool {
    byte == b'/'
}

#[cfg(feature = "hip")]
impl<'a, B: super::backend::Backend> Hip<enc::Path, super::repr::Wide<'a, B>> {
    /// Creates a new `HipPath` from a static string slice without copying the slice.
    ///
    /// This is the `const` shorthand for string literals. For a `'static`
    /// `Path` (or any other `AsRef<Path>` value), use
    /// [`borrowed`](Self::borrowed), which is not `const` because std's
    /// OS-string encoding accessors are not `const`.
    ///
    /// # Representation
    ///
    /// The created `HipPath` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let s = HipPath::from_static("hello");
    /// assert_eq!(s, Path::new("hello"));
    /// ```
    #[inline]
    #[must_use]
    pub const fn from_static(value: &'static str) -> Self {
        Self::from_repr_const(super::repr::Wide::borrowed(value.as_bytes()))
    }

    /// Creates a new `HipPath` from an OS string slice without copying the
    /// slice.
    ///
    /// Requires only `impl AsRef<Path>`: it accepts `&str`, `&OsStr`, and
    /// `&Path` for instance.
    ///
    /// Passing a `'static` `Path` yields a `'static` value as well. To create
    /// a `HipPath` from a `'static` string literal `const`-ly, see
    /// [`from_static`]; `borrowed` itself is not `const` because `AsRef`
    /// conversion is not const.
    ///
    /// # Representation
    ///
    /// The created `HipPath` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let s = HipPath::borrowed("hello");
    /// assert_eq!(s, Path::new("hello"));
    ///
    /// let path: &'static Path = Path::new("static");
    /// let s: HipPath<'static> = HipPath::borrowed(path);
    /// assert_eq!(s, path);
    /// ```
    ///
    #[doc = path_from_static!()]
    #[inline]
    #[must_use]
    pub fn borrowed(value: &'a (impl AsRef<Path> + ?Sized)) -> Self {
        Self::from_inner_borrowed(value.as_ref())
    }
}

#[cfg(feature = "small")]
impl<'a, B: super::backend::Backend> Hip<enc::Path, super::repr::Small<'a, B>> {
    /// Creates a new `HipPath` from a static string slice without copying the slice.
    ///
    /// This is the `const` shorthand for string literals. For a `'static`
    /// `Path` (or any other `AsRef<Path>` value), use
    /// [`borrowed`](Self::borrowed), which is not `const` because std's
    /// OS-string encoding accessors are not `const`.
    ///
    /// # Representation
    ///
    /// The created `HipPath` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let s = HipPath::from_static("hello");
    /// assert_eq!(s, Path::new("hello"));
    /// ```
    #[inline]
    #[must_use]
    pub const fn from_static(value: &'static str) -> Self {
        Self::from_repr_const(super::repr::Small::borrowed(value.as_bytes()))
    }

    /// Creates a new `HipPath` from an OS string slice without copying the
    /// slice.
    ///
    /// Requires only `impl AsRef<Path>`: it accepts `&str`, `&OsStr`, and
    /// `&Path` for instance.
    ///
    /// Passing a `'static` `Path` yields a `'static` value as well. To create
    /// a `HipPath` from a `'static` string literal `const`-ly, see
    /// [`from_static`]; `borrowed` itself is not `const` because `AsRef`
    /// conversion is not const.
    ///
    /// # Representation
    ///
    /// The created `HipPath` is _borrowed_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// # use hipstr::HipPath;
    /// # use std::path::Path;
    /// let s = HipPath::borrowed("hello");
    /// assert_eq!(s, Path::new("hello"));
    ///
    /// let path: &'static Path = Path::new("static");
    /// let s: HipPath<'static> = HipPath::borrowed(path);
    /// assert_eq!(s, path);
    /// ```
    ///
    #[doc = path_from_static!()]
    #[inline]
    #[must_use]
    pub fn borrowed(value: &'a (impl AsRef<Path> + ?Sized)) -> Self {
        Self::from_inner_borrowed(value.as_ref())
    }
}

/// The path operations, once for [`Hip`] and [`HipMut`] (see
/// [`Buf`](crate::buf::Buf)); edited in place on Unix, through `PathBuf`
/// elsewhere.
pub(crate) mod ops {
    #[cfg(unix)]
    use std::ffi::OsStr;
    #[cfg(unix)]
    use std::path::Path;

    use crate::buf::Buf;
    use crate::enc;

    /// The offset just past `piece`, which must be a slice of `path`.
    #[cfg(unix)]
    #[inline]
    fn offset_after(path: &Path, piece: &OsStr) -> usize {
        let outer = path.as_os_str().as_encoded_bytes();
        let inner = piece.as_encoded_bytes();
        // SAFETY: `piece` is a subslice of this path (`file_name` and
        // `file_stem` return subslices of their input), so both pointers are
        // in the same allocation and `inner` starts at or after `outer`.
        // Unlike subtracting addresses, this states that precondition and
        // lets Miri check it.
        let start = unsafe { inner.as_ptr().byte_offset_from_unsigned(outer.as_ptr()) };
        start + inner.len()
    }

    /// `PathBuf::push` on Unix: an absolute `path` replaces the current
    /// one; otherwise a separator is added unless the current path is empty
    /// or already ends with one.
    #[cfg(unix)]
    pub(crate) fn push<B: Buf<E = enc::Path>>(b: &mut B, path: &Path) {
        let add = path.as_os_str().as_encoded_bytes();
        if add.first() == Some(&b'/') {
            // SAFETY: empty, then a whole OS string: valid
            unsafe { b.truncate_bytes(0) };
        } else if b.bytes().last().is_some_and(|&c| c != b'/') {
            // SAFETY: any bytes are a valid OS string on Unix
            unsafe { b.push_bytes(b"/") };
        }
        // SAFETY: any bytes are a valid OS string on Unix
        unsafe { b.push_bytes(add) };
    }

    /// Truncates to the parent (see `PathBuf::pop`).
    pub(crate) fn pop<B: Buf<E = enc::Path>>(b: &mut B) -> bool {
        let Some(parent) = b.inner().parent() else {
            return false;
        };
        let len = parent.as_os_str().len();
        // SAFETY: the parent is a prefix of the path
        unsafe { b.truncate_bytes(len) };
        true
    }

    /// `PathBuf::set_file_name` on Unix: pop the file name, then push the
    /// new one (a path without a file name is only pushed to).
    #[cfg(unix)]
    pub(crate) fn set_file_name<B: Buf<E = enc::Path>>(b: &mut B, file_name: &OsStr) {
        if b.inner().file_name().is_some() {
            let popped = pop(b);
            debug_assert!(popped);
        }
        push(b, Path::new(file_name));
    }

    /// `PathBuf::set_extension` on Unix (the extension already validated).
    #[cfg(unix)]
    pub(crate) fn set_extension<B: Buf<E = enc::Path>>(b: &mut B, extension: &OsStr) -> bool {
        let Some(stem) = b.inner().file_stem() else {
            return false;
        };
        // truncate just after the file stem, which drops the old extension
        let end = offset_after(b.inner(), stem);
        // SAFETY: what precedes the file stem ends at a separator (or is
        // empty), any bytes being a valid OS string on Unix
        unsafe { b.truncate_bytes(end) };
        let extension = extension.as_encoded_bytes();
        if !extension.is_empty() {
            // SAFETY: any bytes are a valid OS string on Unix
            unsafe {
                b.push_bytes(b".");
                b.push_bytes(extension);
            }
        }
        true
    }

    /// `PathBuf::add_extension` on Unix (the extension already validated).
    #[cfg(unix)]
    pub(crate) fn add_extension<B: Buf<E = enc::Path>>(b: &mut B, extension: &OsStr) -> bool {
        let Some(name) = b.inner().file_name() else {
            return false;
        };
        let extension = extension.as_encoded_bytes();
        if !extension.is_empty() {
            // truncate just after the file name, dropping a separator
            let end = offset_after(b.inner(), name);
            // SAFETY: what precedes the file name ends at a separator (or is
            // empty), any bytes being a valid OS string on Unix
            unsafe { b.truncate_bytes(end) };
            // SAFETY: any bytes are a valid OS string on Unix
            unsafe {
                b.push_bytes(b".");
                b.push_bytes(extension);
            }
        }
        true
    }
}

/// The `PathBuf` operations of the guard (see [`HipMut`]): in place on
/// Unix; elsewhere through the value's own methods (a `PathBuf` round trip).
impl<'a, R: crate::repr::ReprOps<'a>> HipMut<'_, 'a, enc::Path, R> {
    /// Extends the path (see `PathBuf::push`).
    pub fn push(&mut self, path: impl AsRef<Path>) {
        #[cfg(unix)]
        ops::push(self, path.as_ref());
        #[cfg(not(unix))]
        self.with_hip(|hip| hip.push(path));
    }

    /// Truncates to the parent (see `PathBuf::pop`); returns `false`, doing
    /// nothing, if there is none.
    pub fn pop(&mut self) -> bool {
        ops::pop(self)
    }

    /// Replaces the file name (see `PathBuf::set_file_name`).
    pub fn set_file_name(&mut self, file_name: impl AsRef<OsStr>) {
        #[cfg(unix)]
        ops::set_file_name(self, file_name.as_ref());
        #[cfg(not(unix))]
        self.with_hip(|hip| hip.set_file_name(file_name));
    }

    /// Replaces the extension (see `PathBuf::set_extension`).
    ///
    /// # Panics
    ///
    /// If the extension contains a path separator.
    pub fn set_extension(&mut self, extension: impl AsRef<OsStr>) -> bool {
        let extension = extension.as_ref();
        validate_extension(extension);
        #[cfg(unix)]
        {
            ops::set_extension(self, extension)
        }
        #[cfg(not(unix))]
        self.with_hip(|hip| hip.set_extension(extension))
    }

    /// Appends an extension (see `PathBuf::add_extension`).
    ///
    /// # Panics
    ///
    /// If the extension contains a path separator.
    pub fn add_extension(&mut self, extension: impl AsRef<OsStr>) -> bool {
        let extension = extension.as_ref();
        validate_extension(extension);
        #[cfg(unix)]
        {
            ops::add_extension(self, extension)
        }
        #[cfg(not(unix))]
        self.with_hip(|hip| hip.add_extension(extension))
    }
}
