#!/usr/bin/env python3
"""Std compatibility ledger.

Lists the stable inherent methods and trait impls of the std owned types that
hipstr mirrors, and checks them against hipstr's own rustdoc JSON.

    rustup component add rust-docs-json --toolchain nightly
    cargo +nightly rustdoc --all-features -- -Zunstable-options --output-format json
    python3 compat/ledger.py           # check: exit 1 on gaps or a stale LEDGER.md
    python3 compat/ledger.py --traits  # also check std trait parity
    python3 compat/ledger.py --write   # regenerate compat/LEDGER.md and UNSTABLE.md
    python3 compat/ledger.py --list    # print every std method and its status

`compat/ledger.toml` lists the std methods hipstr deliberately does not provide,
with the reason; any other std method hipstr lacks is a failure. The full
table, with each method's status, is kept in the repo as `compat/LEDGER.md`;
`compat/UNSTABLE.md` lists the std methods not stable at the MSRV, as
candidates for later (not checked: it follows the nightly).
"""
import glob
from functools import cache
import json
import os
import subprocess
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# hipstr family -> std types whose API it mirrors (owned, then borrowed)
FAMILIES = {
    "bytes": [("alloc", "Vec"), ("core", "[u8]"), ("std", "[u8]")],
    "str": [("alloc", "String"), ("core", "str"), ("std", "str")],
    "cstr": [("alloc", "CString"), ("core", "CStr"), ("std", "CStr")],
    "os_str": [("std", "OsString"), ("std", "OsStr")],
    "path": [("std", "PathBuf"), ("std", "Path")],
    # `BString` dereferences to `Vec<u8>`
    "bstr": [("alloc", "Vec"), ("core", "[u8]"), ("std", "[u8]")],
}
HIP = {
    "bytes": "Bytes",
    "str": "Str",
    "cstr": "CStr",
    "os_str": "OsStr",
    "path": "Path",
    "bstr": "BStr",
}


# The fixed-capacity inline types mirror the same std APIs, but never allocate:
# `done` is what they implement themselves, `deref` what they inherit from the
# borrowed type, and the rest is deliberately absent for one reason.
INLINE_TITLES = {
    "str": "`InlineStr` vs `String` / `str`",
    "bytes": "`InlineBytes` vs `Vec<u8>` / `[u8]`",
    "cstr": "`InlineCStr` vs `CString` / `CStr`",
    "os_str": "`InlineOsStr` vs `OsString` / `OsStr`",
    "path": "`InlinePath` vs `PathBuf` / `Path`",
    "bstr": "`InlineBStr` vs `BString` / `[u8]`",
}

INLINE_REASON = "fixed capacity: the inline types are `Copy` and never allocate"


@cache
def sysroot_json(krate):
    sysroot = subprocess.check_output(
        ["rustc", "+nightly", "--print", "sysroot"], text=True
    ).strip()
    return json.load(open(os.path.join(sysroot, "share/doc/rust/json", krate + ".json")))


def ty(t):
    """Renders a rustdoc JSON type, roughly."""
    if t is None:
        return "?"
    (k, v), = t.items()
    if k == "resolved_path":
        args = v.get("args") or {}
        a = args.get("angle_bracketed", {}).get("args", [])
        parts = []
        for x in a:
            if "type" in x:
                parts.append(ty(x["type"]))
            elif "lifetime" in x:
                parts.append(x["lifetime"])
            elif "const" in x:
                parts.append(x["const"].get("expr", "N"))
        name = v["path"].split("::")[-1]
        return name + (f"<{', '.join(parts)}>" if parts else "")
    if k == "primitive":
        return v
    if k == "generic":
        return v
    if k == "borrowed_ref":
        return "&" + ("mut " if v["is_mutable"] else "") + ty(v["type"])
    if k == "slice":
        return f"[{ty(v)}]"
    if k == "array":
        return f"[{ty(v['type'])}; {v['len']}]"
    if k == "tuple":
        return "(" + ", ".join(ty(x) for x in v) + ")"
    if k == "raw_pointer":
        return "*" + ("mut " if v["is_mutable"] else "const ") + ty(v["type"])
    if k == "qualified_path":
        return ty(v["self_type"]) + "::" + v["name"]
    if k == "impl_trait":
        return "impl _"
    if k == "dyn_trait":
        return "dyn _"
    return k


def msrv():
    cargo = tomllib.load(open(os.path.join(ROOT, "Cargo.toml"), "rb"))
    return tuple(int(x) for x in cargo["package"]["rust-version"].split("."))


MSRV = msrv()


def stable(item):
    """Stable at the crate's MSRV."""
    s = item.get("stability")
    if s is None or not isinstance(s["level"], dict):
        return False
    since = s["level"]["stable"]["since"]
    if since == "CURRENT_RUSTC_VERSION":
        return False
    return tuple(int(x) for x in since.split(".")) <= MSRV


def stability(item):
    """`unstable (feature)` or `stable since X (feature)`, `None` if unknown."""
    s = item.get("stability")
    if s is None:
        return None
    if isinstance(s["level"], dict):
        since = s["level"]["stable"]["since"]
        if since == "CURRENT_RUSTC_VERSION":
            since = "next release"
        return f"stable since {since} (`{s['feature']}`)"
    return f"unstable (`{s['feature']}`)"


def find_type(d, name):
    idx = d["index"]
    if name.startswith("["):
        return None
    for v in idx.values():
        if v.get("name") == name and v.get("crate_id") == 0 and (
            "struct" in v["inner"] or "primitive" in v["inner"]
        ):
            return v
    raise KeyError(name)


# The inherent methods `alloc` adds to `[T]`, which rustdoc's JSON references
# but does not ship: `std.json` carries `paths` entries `std::slice::sort_by_key`
# and `std::slice::join` of `kind: function` whose ids are absent from its
# index, and `alloc.json` has no `impl<T> [T]` block at all. They are listed
# here explicitly (name -> mutable receiver) instead of being parsed out of the
# sources; `check_invisible_are_still_invisible()` fails if rustdoc starts
# exposing one, so the list cannot silently rot.
ALLOC_SLICE_METHODS = {
    "sort": True,
    "sort_by": True,
    "sort_by_key": True,
    "sort_by_cached_key": True,
    "to_vec": False,
    "to_ascii_lowercase": False,
    "to_ascii_uppercase": False,
    "concat": False,
    "repeat": False,
    "join": False,
}


def check_invisible_are_still_invisible():
    """The listed methods must still be missing from the JSON, not just unused."""
    for krate in ("alloc", "std"):
        d = sysroot_json(krate)
        idx, paths = d["index"], d.get("paths", {})
        for pid, p in paths.items():
            path = p.get("path", [])
            if (
                p.get("kind") == "function"
                and len(path) == 3
                and path[1] == "slice"
                and path[-1] in ALLOC_SLICE_METHODS
                and str(pid) in idx
            ):
                return (
                    f"rustdoc now exposes {'.'.join(path)}: drop it from "
                    "ALLOC_SLICE_METHODS in compat/ledger.py"
                )
    return None


def impls_of(d, name):
    idx = d["index"]
    if name in ("[u8]", "str"):
        # two sources: the impls attached to the primitive item, and the impls
        # a downstream crate (`std`) writes for it (`impl [S]`, `impl str`),
        # which rustdoc does not attach to the primitive. `alloc` has no
        # primitive items at all, only such impls.
        ids = []
        primitive = "slice" if name == "[u8]" else "str"
        for v in idx.values():
            if v.get("name") == primitive and "primitive" in v["inner"]:
                ids.extend(v["inner"]["primitive"]["impls"])
        accepted = ("[u8]", "[T]", "[S]") if name == "[u8]" else ("str",)
        ids.extend(
            k
            for k, v in idx.items()
            if "impl" in v["inner"] and ty(v["inner"]["impl"]["for"]) in accepted
        )
        seen, out = set(), []
        for i in ids:
            if str(i) not in seen and str(i) in idx:
                seen.add(str(i))
                out.append(idx[str(i)])
        return out
    try:
        t = find_type(d, name)
    except KeyError:
        # the crate only adds inherent impls for a type it re-exports
        # (`alloc` and `CStr`, for instance)
        return [
            v
            for v in idx.values()
            if "impl" in v["inner"]
            and ty(v["inner"]["impl"]["for"]).split("<")[0] == name
        ]
    inner = t["inner"].get("struct") or t["inner"].get("primitive")
    return [idx[str(i)] for i in inner["impls"]]


def is_self(impl, name):
    f = ty(impl["inner"]["impl"]["for"])
    if name == "[u8]":
        # rustdoc names the element type after the impl's own parameter:
        # `[T]` in core and alloc, `[S]` in std
        return f in ("[u8]", "[T]", "[S]")
    return f.split("<")[0] == name or f == name


def future_items(fam):
    """Public std methods not stable at the MSRV: unstable or stabilized later."""
    stable_names = set(std_items(fam)[0])
    methods = {}
    for krate, name in FAMILIES[fam]:
        d = sysroot_json(krate)
        idx = d["index"]
        for impl in impls_of(d, name):
            im = impl["inner"]["impl"]
            if im.get("is_synthetic") or im.get("blanket_impl") is not None:
                continue
            if im["trait"] is not None or not is_self(impl, name):
                continue
            for i in im["items"]:
                m = idx.get(str(i))
                if not (m and "function" in m["inner"] and m["visibility"] == "public"):
                    continue
                st = stability(m)
                if st is None or stable(m) or m["name"] in stable_names:
                    continue
                inputs = m["inner"]["function"]["sig"]["inputs"]
                has_self = bool(inputs) and inputs[0][0] == "self"
                receiver = ty(inputs[0][1]) if has_self else ""
                has_self = has_self and receiver.startswith("&")
                mutable = has_self and receiver.startswith("&mut ")
                methods.setdefault(m["name"], (f"{name}::{m['name']}", mutable, has_self, st))
    return methods


def std_items(fam):
    methods, traits = {}, {}
    for krate, name in FAMILIES[fam]:
        d = sysroot_json(krate)
        idx = d["index"]
        for impl in impls_of(d, name):
            im = impl["inner"]["impl"]
            if im.get("is_synthetic") or im.get("blanket_impl") is not None:
                continue
            # an impl list may carry impls of neighbouring types (the
            # `slice` primitive's page lists some `str` impls, and vice
            # versa): keep only this type's, for the traits too
            if not is_self(impl, name):
                continue
            if im["trait"] is None:
                for i in im["items"]:
                    m = idx.get(str(i))
                    if m and "function" in m["inner"] and stable(m) and m["visibility"] == "public":
                        inputs = m["inner"]["function"]["sig"]["inputs"]
                        has_self = bool(inputs) and inputs[0][0] == "self"
                        receiver = ty(inputs[0][1]) if has_self else ""
                        has_self = has_self and receiver.startswith("&")
                        mutable = has_self and receiver.startswith("&mut ")
                        methods.setdefault(m["name"], (f"{name}::{m['name']}", mutable, has_self))
            elif stable(impl):
                tr = ty({"resolved_path": im["trait"]})
                f = ty(im["for"])
                traits.setdefault(f"impl {tr} for {f}", name)
    if fam in ("bytes", "bstr"):
        for name, mutable in ALLOC_SLICE_METHODS.items():
            methods.setdefault(name, (f"[u8]::{name}", mutable, True))
    return methods, traits


def hip_items():
    path = os.path.join(ROOT, "target/doc/hipstr.json")
    d = json.load(open(path))
    idx = d["index"]
    hip = [v for v in idx.values() if v.get("name") == "Hip" and "struct" in v["inner"]][0]
    methods = {}  # encoding -> names
    traits = []
    for i in hip["inner"]["struct"]["impls"]:
        impl = idx[str(i)]
        im = impl["inner"]["impl"]
        if im.get("is_synthetic") or im.get("blanket_impl") is not None:
            continue
        f = ty(im["for"])
        if im["trait"] is None:
            enc = f[len("Hip<"):].split(",")[0].split("::")[-1]
            for j in im["items"]:
                m = idx.get(str(j))
                if m and "function" in m["inner"] and m["visibility"] == "public":
                    methods.setdefault(enc, set()).add(m["name"])
        else:
            traits.append(f"impl {ty({'resolved_path': im['trait']})} for {f}")
    # trait impls where Hip is the trait argument (e.g. `PartialEq<Hip<..>> for str`)
    for v in idx.values():
        im = v["inner"].get("impl")
        if im and im["trait"] and v.get("crate_id") == 0 and "Hip<" in ty({"resolved_path": im["trait"]}):
            traits.append(f"impl {ty({'resolved_path': im['trait']})} for {ty(im['for'])}")
    deref = {"Bytes": "[u8]", "Str": "str", "CStr": "CStr", "OsStr": "OsStr", "Path": "Path"}
    return methods, traits, deref


def hip_trait_names():
    """Trait names implemented for each family's `Hip` type.

    Generic `Hip<E, R>` impls apply to every family when `E: Encoding` or
    unconstrained; `E: Unconstrained` covers the byte families only.
    """
    path = os.path.join(ROOT, "target/doc/hipstr.json")
    d = json.load(open(path))
    idx = d["index"]
    hip = [v for v in idx.values() if v.get("name") == "Hip" and "struct" in v["inner"]][0]
    by_family = {fam: set() for fam in HIP}
    for i in hip["inner"]["struct"]["impls"]:
        impl = idx.get(str(i))
        if not impl:
            continue
        im = impl["inner"]["impl"]
        if im.get("is_synthetic") or im.get("blanket_impl") is not None or im["trait"] is None:
            continue
        target = ty(im["for"])
        if not target.startswith("Hip<"):
            continue
        encoding = target[len("Hip<"):].split(",", 1)[0].strip()
        if encoding == "E":
            bounds = set()
            for param in im.get("generics", {}).get("params", []):
                kind = param.get("kind", {}).get("type")
                if param.get("name") == "E" and kind:
                    for bound in kind.get("bounds", []):
                        tb = bound.get("trait_bound")
                        if tb:
                            bounds.add(tb["trait"]["path"].split("::")[-1])
            families = ("bytes", "bstr") if "Unconstrained" in bounds else tuple(HIP)
        else:
            families = tuple(fam for fam, enc in HIP.items() if enc == encoding)
        base = ty({"resolved_path": im["trait"]}).split("<", 1)[0]
        for fam in families:
            by_family[fam].add(base)
    return by_family


def trait_statuses():
    """Yields (family, std trait, status) for stable owned-type traits."""
    ledger = tomllib.load(open(os.path.join(ROOT, "compat/ledger.toml"), "rb"))
    have = hip_trait_names()
    for fam in HIP:
        _, straits = std_items(fam)
        owned = FAMILIES[fam][0][1]
        na = ledger.get(fam, {}).get("n/a traits", {})
        for signature in sorted(t for t, name in straits.items() if name == owned):
            base = signature[len("impl "):].split(" for ", 1)[0].split("<", 1)[0]
            if base in have[fam]:
                status = "done"
            elif base == "Index" and "Deref" in have[fam]:
                status = "deref"
            elif base == "IndexMut" and "DerefMut" in have[fam]:
                status = "deref"
            elif base in na:
                status = "n/a: " + na[base]
            else:
                status = "MISSING"
            yield fam, signature, status


def inline_items():
    """Inherent method names of the fixed-capacity types, per encoding."""
    path = os.path.join(ROOT, "target/doc/hipstr.json")
    d = json.load(open(path))
    idx = d["index"]
    inline = [v for v in idx.values() if v.get("name") == "Inline" and "struct" in v["inner"]][0]
    generic, per = set(), {}
    for i in inline["inner"]["struct"]["impls"]:
        impl = idx.get(str(i))
        if not impl:
            continue
        im = impl["inner"]["impl"]
        if im.get("trait") is not None or im.get("is_synthetic"):
            continue
        names = {
            idx[str(j)]["name"]
            for j in im["items"]
            if idx.get(str(j)) and "function" in idx[str(j)]["inner"]
        }
        if not names:
            continue
        rendered = ty(im["for"])
        arg = rendered[len("Inline<"):].split(",")[0].strip() if rendered.startswith("Inline<") else ""
        if arg in HIP.values():
            per.setdefault(arg, set()).update(names)
            continue
        bounds = set()
        for param in im.get("generics", {}).get("params", []):
            kind = param.get("kind", {}).get("type")
            if kind:
                for bound in kind.get("bounds", []):
                    tb = bound.get("trait_bound")
                    if tb:
                        bounds.add(tb["trait"]["path"].split("::")[-1])
        if "Unconstrained" in bounds:
            for enc in ("Bytes", "BStr"):
                per.setdefault(enc, set()).update(names)
        else:
            generic |= names
    return {enc: generic | per.get(enc, set()) for enc in HIP.values()}


def inline_statuses():
    """Yields (family, std method, status) for the inline types."""
    methods = inline_items()
    for fam, enc in HIP.items():
        smethods, _ = std_items(fam)
        have = methods.get(enc, set())
        borrowed = FAMILIES[fam][1][1]
        for name, (where, mutable, has_self) in sorted(smethods.items()):
            if name in have:
                st = "done"
            elif where.startswith(borrowed + "::") and has_self and (not mutable or fam in DEREF_MUT):
                st = "deref"
            else:
                st = "n/a: " + INLINE_REASON
            yield fam, where, st


# families whose values dereference mutably (copy-on-write)
DEREF_MUT = {"bytes", "str", "bstr"}


def statuses():
    """Yields (family, std method, status) for every stable std method."""
    ledger = tomllib.load(open(os.path.join(ROOT, "compat/ledger.toml"), "rb"))
    methods, _, _ = hip_items()
    for fam, enc in HIP.items():
        smethods, _ = std_items(fam)
        have = methods.get(enc, set()) | methods.get("E", set())
        na = ledger.get(fam, {}).get("n/a", {})
        adapted = ledger.get(fam, {}).get("adapted", {})
        borrowed = FAMILIES[fam][1][1]
        for name, (where, mutable, has_self) in sorted(smethods.items()):
            if name in have:
                st = "adapted: " + adapted[name] if name in adapted else "done"
            elif where.startswith(borrowed + "::") and has_self and not mutable:
                st = "deref"  # reached through `Deref<Target = borrowed>`
            elif where.startswith(borrowed + "::") and has_self and fam in DEREF_MUT:
                st = "deref"  # reached through `DerefMut` (copy-on-write)
            elif name in na:
                st = "n/a: " + na[name]
            else:
                st = "MISSING"
            yield fam, where, st


TITLES = {
    "bytes": "Byte strings (`HipBytes`, `SmallBytes`, `TinyBytes`) vs `Vec<u8>` / `[u8]`",
    "str": "Strings (`HipStr`, `SmallStr`, `TinyStr`) vs `String` / `str`",
    "cstr": "C strings (`HipCStr`, `SmallCStr`, `TinyCStr`) vs `CString` / `CStr`",
    "os_str": "OS strings (`HipOsStr`, `SmallOsStr`, `TinyOsStr`) vs `OsString` / `OsStr`",
    "path": "Paths (`HipPath`, `SmallPath`, `TinyPath`) vs `PathBuf` / `Path`",
    "bstr": "bstr byte strings (`HipBStr`, …) vs `BString` (= `Vec<u8>`) / `[u8]`",
}


def render(rows):
    msrv = ".".join(map(str, MSRV))
    out = [
        "# Std method parity ledger",
        "",
        "<!-- generated by `python3 compat/ledger.py --write`; do not edit -->",
        "",
        f"Every stable (at the MSRV, {msrv}) inherent method of the std types each family",
        "mirrors, and how hipstr provides it:",
        "",
        "- **done**: an inherent method of the same name and shape;",
        "- **adapted**: an inherent method whose signature or return type differs",
        "  for storage/ownership reasons (reasons in `compat/ledger.toml`);",
        "- **deref**: a method of the borrowed type, reached through `Deref` (or, for",
        "  `&mut self` methods, the copy-on-write `DerefMut` of bytes, `str` and `BStr`);",
        "- **n/a**: deliberately not provided (reasons in `compat/ledger.toml`).",
        "",
        "The fixed-capacity `Inline*` types are covered by a reference section at",
        "the end: they never allocate, so most of the std API is absent by design.",
        "",
    ]
    for fam in HIP:
        fam_rows = [r for r in rows if r[0] == fam]
        counts = {}
        for _, _, st in fam_rows:
            k = st.split(":")[0]
            counts[k] = counts.get(k, 0) + 1
        summary = ", ".join(f"{v} {k}" for k, v in sorted(counts.items()))
        out += [f"## {TITLES[fam]}", "", summary, "", "| std method | status |", "|---|---|"]
        out += [f"| `{where}` | {st} |" for _, where, st in fam_rows]
        out.append("")
    out += [render_inline(), ""]
    return "\n".join(out)


def render_inline():
    """The fixed-capacity types: what they implement, what they inherit."""
    rows = list(inline_statuses())
    out = [
        "## Inline types (fixed capacity)",
        "",
        "`InlineStr`, `InlineBytes`, `InlineCStr`, `InlineBStr`, `InlineOsStr` and",
        "`InlinePath` (and the capacity-generic `inline::Inline<E, N>`): `Copy`,",
        "never allocating, so they mirror only what fits in a fixed buffer.",
        "",
        "- **done**: an inherent (mostly `const`) method of the same name;",
        "- **deref**: inherited from the borrowed type through `Deref`;",
        f"- **n/a**: not provided, always for the same reason: {INLINE_REASON}.",
        "",
        "Unlike the sections above, this one is a reference, not a check: a",
        "missing method here is a design consequence, not a gap.",
        "",
        "| family | done | deref | n/a |",
        "|---|---|---|---|",
    ]
    for fam in HIP:
        fam_rows = [r for r in rows if r[0] == fam]
        counts = {"done": 0, "deref": 0, "n/a": 0}
        for _, _, st in fam_rows:
            counts[st.split(":")[0]] += 1
        out.append(
            f"| {INLINE_TITLES[fam]} | {counts['done']} | {counts['deref']} | {counts['n/a']} |"
        )
    out.append("")
    for fam in HIP:
        done = [(where, st) for f, where, st in rows if f == fam and st == "done"]
        out += [f"### {INLINE_TITLES[fam]}", ""]
        if done:
            out += ["| inherent method |", "|---|"]
            out += [f"| `{where}` |" for where, _ in done]
        else:
            out.append("None.")
        out.append("")
    return "\n".join(out)


def render_future():
    """Candidates for later: std methods not stable at the MSRV."""
    methods, _, _ = hip_items()
    msrv = ".".join(map(str, MSRV))
    out = [
        "# Std methods not yet stable at the MSRV",
        "",
        "<!-- generated by `python3 compat/ledger.py --write`; do not edit -->",
        "",
        f"Unstable std methods, and those stabilized after the MSRV ({msrv}), of the",
        "types each family mirrors: candidates to implement once they are stable at",
        "the MSRV. Unlike `LEDGER.md`, this list follows the nightly used to generate",
        "it and is not checked by CI.",
        "",
        "- **done**: hipstr already has a method of that name;",
        "- **via deref**: a method of the borrowed type, available through `Deref`",
        "  once stable (`&mut self` ones only for bytes, `str` and `BStr`);",
        "- **candidate**: would need an implementation in hipstr.",
        "",
    ]
    for fam, enc in HIP.items():
        have = methods.get(enc, set()) | methods.get("E", set())
        borrowed = FAMILIES[fam][1][1]
        rows = []
        for name, (where, mutable, has_self, st) in sorted(future_items(fam).items()):
            if name in have:
                status = "done"
            elif where.startswith(borrowed + "::") and has_self and (not mutable or fam in DEREF_MUT):
                status = "via deref"
            else:
                status = "candidate"
            rows.append(f"| `{where}` | {st} | {status} |")
        out += [f"## {TITLES[fam]}", ""]
        if rows:
            out += ["| std method | stability | hipstr |", "|---|---|---|", *rows]
        else:
            out.append("None.")
        out.append("")
    return "\n".join(out)


def main():
    stale = check_invisible_are_still_invisible()
    if stale:
        print(stale)
        sys.exit(1)
    rows = list(statuses())
    path = os.path.join(ROOT, "compat/LEDGER.md")
    text = render(rows)
    if "--write" in sys.argv:
        open(path, "w").write(text)
        open(os.path.join(ROOT, "compat/UNSTABLE.md"), "w").write(render_future())
    if "--list" in sys.argv:
        for fam, where, st in rows:
            print(f"{fam:7} {where:40} {st}")
    missing_traits = []
    if "--traits" in sys.argv:
        for fam, signature, status in trait_statuses():
            print(f"{fam:7} trait  {signature}  [{status}]")
            if status == "MISSING":
                missing_traits.append((fam, signature))
    missing = [(f, w) for f, w, st in rows if st == "MISSING"]
    for fam, where in missing:
        print(f"{fam:7} {where:40} MISSING")
    if missing:
        print(f"\n{len(missing)} std method(s) neither implemented nor listed as n/a in compat/ledger.toml")
        sys.exit(1)
    if missing_traits:
        print(
            f"\n{len(missing_traits)} std trait(s) neither implemented nor listed under "
            "n/a traits in compat/ledger.toml"
        )
        sys.exit(1)
    if not os.path.exists(path) or open(path).read() != text:
        print("compat/LEDGER.md is out of date: run `python3 compat/ledger.py --write`")
        sys.exit(1)
    print("std method parity: ok")
    if "--traits" in sys.argv:
        print("std trait parity: ok")


if __name__ == "__main__":
    main()
