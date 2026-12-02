//! Link targets for docs that mention items of another feature.
//!
//! Every family and every size is behind a feature, and the docs
//! cross-reference them: the crate page lists the three sizes, each family
//! page names its crate-root alias, `bstr` points at the other byte families.
//! An intra-doc link to an item that the feature set leaves out does not
//! resolve: `cargo doc` warns (fails with `-D warnings`) and the page shows
//! the text without a link.
//!
//! Each macro below expands to a Markdown link reference definition,
//! `[label]: target`. The target is the item itself when its features are
//! enabled, and otherwise its page on docs.rs, which is built with every
//! feature, at the version being documented. A doc comment uses the label and
//! ends with the definition, after a blank line:
//!
//! ```text
//! //! UTF-8 strings: [`HipStr`], …
//! //!
//! #![doc = hip_str!()]
//! ```
//!
//! The macro takes an optional label, for a block that already uses the
//! default one for another target: `hip_str!("crate::HipStr")` defines
//! `[crate::HipStr]`, used as ``[`HipStr`][crate::HipStr]``.
//! Labels are case-insensitive in Markdown: `` [`path`] `` and `` [`Path`] ``
//! are one label, so the family modules are labelled `crate::path` and so on.
//!
//! The `lint` CI job builds the docs of every feature alone and every pair of
//! features, with `-D warnings`.

/// A link reference definition to a page of the docs.rs build of this
/// version.
#[allow(unused_macros)]
macro_rules! docs_rs {
    ($label:literal, $page:literal) => {
        concat!(
            "[",
            $label,
            "]: https://docs.rs/hipstr/",
            env!("CARGO_PKG_VERSION"),
            "/hipstr/",
            $page
        )
    };
}
#[allow(unused_imports)]
pub(crate) use docs_rs;

/// Defines one macro per link: `name: "default label" => "local target" if
/// cfg, else "docs.rs page";`.
macro_rules! doc_links {
    ($($name:ident: $label:literal => $local:literal if $cfg:meta, else $page:literal;)*) => {$(
        #[cfg($cfg)]
        #[allow(unused_macros)]
        macro_rules! $name {
            () => { concat!("[", $label, "]: ", $local) };
            ($l:literal) => { concat!("[", $l, "]: ", $local) };
        }
        #[cfg(not($cfg))]
        #[allow(unused_macros)]
        macro_rules! $name {
            () => { crate::doc_links::docs_rs!($label, $page) };
            ($l:literal) => { crate::doc_links::docs_rs!($l, $page) };
        }
        // by path too, for the crate page, which comes before this module
        #[allow(unused_imports)]
        pub(crate) use $name;
    )*};
}

doc_links! {
    // crate-root aliases
    hip_str: "`HipStr`" => "crate::HipStr" if all(feature = "hip", feature = "str"), else "type.HipStr.html";
    small_str: "`SmallStr`" => "crate::SmallStr" if all(feature = "small", feature = "str"), else "type.SmallStr.html";
    tiny_str: "`TinyStr`" => "crate::TinyStr" if all(feature = "tiny", feature = "str"), else "type.TinyStr.html";
    local_hip_str: "`LocalHipStr`" => "crate::LocalHipStr" if all(feature = "hip", feature = "str"), else "type.LocalHipStr.html";
    hip_bytes: "`HipBytes`" => "crate::HipBytes" if all(feature = "hip", feature = "bytes"), else "type.HipBytes.html";
    small_bytes: "`SmallBytes`" => "crate::SmallBytes" if all(feature = "small", feature = "bytes"), else "type.SmallBytes.html";
    tiny_bytes: "`TinyBytes`" => "crate::TinyBytes" if all(feature = "tiny", feature = "bytes"), else "type.TinyBytes.html";
    hip_os_str: "`HipOsStr`" => "crate::HipOsStr" if all(feature = "hip", feature = "osstr"), else "type.HipOsStr.html";
    hip_cstr: "`HipCStr`" => "crate::HipCStr" if all(feature = "hip", feature = "cstr"), else "type.HipCStr.html";
    hip_bstr: "`HipBStr`" => "crate::HipBStr" if all(feature = "hip", feature = "bstr"), else "type.HipBStr.html";
    hip_path: "`HipPath`" => "crate::HipPath" if all(feature = "hip", feature = "path"), else "type.HipPath.html";
    inline_str: "`InlineStr`" => "crate::InlineStr" if feature = "str", else "type.InlineStr.html";
    inline_bytes: "`InlineBytes`" => "crate::InlineBytes" if feature = "bytes", else "type.InlineBytes.html";
    inline_cstr: "`InlineCStr`" => "crate::InlineCStr" if feature = "cstr", else "type.InlineCStr.html";

    // encoding markers and family modules
    enc_os_str: "`OsStr`" => "crate::enc::OsStr" if feature = "std", else "enc/struct.OsStr.html";
    enc_path: "`Path`" => "crate::enc::Path" if feature = "std", else "enc/struct.Path.html";
    enc_bstr: "`BStr`" => "crate::enc::BStr" if feature = "bstr", else "enc/struct.BStr.html";
    mod_bstr: "crate::bstr" => "crate::bstr" if feature = "bstr", else "bstr/index.html";
    mod_bytes: "crate::bytes" => "crate::bytes" if feature = "bytes", else "bytes/index.html";
    mod_str: "crate::str" => "crate::str" if feature = "str", else "str/index.html";
    mod_cstr: "crate::cstr" => "crate::cstr" if feature = "cstr", else "cstr/index.html";
    mod_os_string: "crate::os_string" => "crate::os_string" if feature = "osstr", else "os_string/index.html";
    mod_path: "crate::path" => "crate::path" if feature = "path", else "path/index.html";
    mod_archived: "`archived`" => "crate::archived" if feature = "rkyv", else "archived/index.html";

    // backend-generic aliases, for the family's own module page
    str_hip: "`HipStr`" => "crate::str::HipStr" if all(feature = "hip", feature = "str"), else "str/type.HipStr.html";
    str_small: "`SmallStr`" => "crate::str::SmallStr" if all(feature = "small", feature = "str"), else "str/type.SmallStr.html";
    str_tiny: "`TinyStr`" => "crate::str::TinyStr" if all(feature = "tiny", feature = "str"), else "str/type.TinyStr.html";
    bytes_hip: "`HipBytes`" => "crate::bytes::HipBytes" if all(feature = "hip", feature = "bytes"), else "bytes/type.HipBytes.html";
    bytes_small: "`SmallBytes`" => "crate::bytes::SmallBytes" if all(feature = "small", feature = "bytes"), else "bytes/type.SmallBytes.html";
    bytes_tiny: "`TinyBytes`" => "crate::bytes::TinyBytes" if all(feature = "tiny", feature = "bytes"), else "bytes/type.TinyBytes.html";
    bstr_hip: "`HipBStr`" => "crate::bstr::HipBStr" if all(feature = "hip", feature = "bstr"), else "bstr/type.HipBStr.html";
    bstr_small: "`SmallBStr`" => "crate::bstr::SmallBStr" if all(feature = "small", feature = "bstr"), else "bstr/type.SmallBStr.html";
    bstr_tiny: "`TinyBStr`" => "crate::bstr::TinyBStr" if all(feature = "tiny", feature = "bstr"), else "bstr/type.TinyBStr.html";
    cstr_hip: "`HipCStr`" => "crate::cstr::HipCStr" if all(feature = "hip", feature = "cstr"), else "cstr/type.HipCStr.html";
    cstr_small: "`SmallCStr`" => "crate::cstr::SmallCStr" if all(feature = "small", feature = "cstr"), else "cstr/type.SmallCStr.html";
    cstr_tiny: "`TinyCStr`" => "crate::cstr::TinyCStr" if all(feature = "tiny", feature = "cstr"), else "cstr/type.TinyCStr.html";
    os_string_hip: "`HipOsStr`" => "crate::os_string::HipOsStr" if all(feature = "hip", feature = "osstr"), else "os_string/type.HipOsStr.html";
    os_string_small: "`SmallOsStr`" => "crate::os_string::SmallOsStr" if all(feature = "small", feature = "osstr"), else "os_string/type.SmallOsStr.html";
    os_string_tiny: "`TinyOsStr`" => "crate::os_string::TinyOsStr" if all(feature = "tiny", feature = "osstr"), else "os_string/type.TinyOsStr.html";
    path_hip: "`HipPath`" => "crate::path::HipPath" if all(feature = "hip", feature = "path"), else "path/type.HipPath.html";
    path_small: "`SmallPath`" => "crate::path::SmallPath" if all(feature = "small", feature = "path"), else "path/type.SmallPath.html";
    path_tiny: "`TinyPath`" => "crate::path::TinyPath" if all(feature = "tiny", feature = "path"), else "path/type.TinyPath.html";

    // methods of one representation
    slice_ref: "`slice_ref`" => "crate::Hip::slice_ref" if feature = "hip", else "type.HipStr.html#method.slice_ref";
    try_slice_ref: "`try_slice_ref`" => "crate::Hip::try_slice_ref" if feature = "hip", else "type.HipStr.html#method.try_slice_ref";
    slice_ref_unchecked: "`slice_ref_unchecked`" => "crate::Hip::slice_ref_unchecked" if feature = "hip", else "type.HipStr.html#method.slice_ref_unchecked";
    str_from_utf8_unchecked: "`from_utf8_unchecked`" => "Self::from_utf8_unchecked" if any(feature = "hip", feature = "small", feature = "tiny"), else "type.HipStr.html#method.from_utf8_unchecked";
    os_str_from_static: "`from_static`" => "Self::from_static" if any(feature = "hip", feature = "small", feature = "tiny"), else "type.HipOsStr.html#method.from_static";
    path_from_static: "`from_static`" => "Self::from_static" if any(feature = "hip", feature = "small", feature = "tiny"), else "type.HipPath.html#method.from_static";

    // methods of every representation, so of none when none is enabled
    hip_convert: "`Hip::convert`" => "crate::Hip::convert" if any(feature = "hip", feature = "small", feature = "tiny"), else "struct.Hip.html#method.convert";
    hip_try_convert: "`Hip::try_convert`" => "crate::Hip::try_convert" if any(feature = "hip", feature = "small", feature = "tiny"), else "struct.Hip.html#method.try_convert";
    hip_to_converted: "`Hip::to_converted`" => "crate::Hip::to_converted" if any(feature = "hip", feature = "small", feature = "tiny"), else "struct.Hip.html#method.to_converted";
    hip_try_to_converted: "`Hip::try_to_converted`" => "crate::Hip::try_to_converted" if any(feature = "hip", feature = "small", feature = "tiny"), else "struct.Hip.html#method.try_to_converted";
    str_from_utf8: "`from_utf8`" => "crate::Hip::from_utf8" if any(feature = "hip", feature = "small", feature = "tiny"), else "type.HipStr.html#method.from_utf8";
    mutate: "`mutate`" => "crate::Hip::mutate" if any(feature = "bytes", feature = "str", feature = "bstr", feature = "osstr"), else "type.HipStr.html#method.mutate";

    // the pattern traits, which need the 3-word representation
    pattern: "`Pattern`" => "crate::pattern::Pattern" if feature = "hip", else "pattern/trait.Pattern.html";
    double_ended_pattern: "`DoubleEndedPattern`" => "crate::pattern::DoubleEndedPattern" if feature = "hip", else "pattern/trait.DoubleEndedPattern.html";
}
