#![allow(
    clippy::redundant_pub_crate,
    reason = "crate-internal items are marked `pub(crate)`, not `pub`"
)]

use const_default::ConstDefault;
pub(crate) mod header;
pub(crate) mod tagged_pointer;

#[derive(Default, Copy, Clone, PartialEq, Eq, Debug)]
#[repr(usize)]
pub enum ZeroUsize {
    #[default]
    ZeroUsize = 0,
}

impl ConstDefault for ZeroUsize {
    const DEFAULT: Self = Self::ZeroUsize;
}
