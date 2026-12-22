# AGENTS.md

Guidance for coding agents working in this repository (`hipstr`, Rust crate).

## Development

- Use `cargo` with the repository's Rust 1.100 MSRV-compatible code; avoid new unstable features outside `cfg(test)`/`cfg(docsrs)` gates.
- Keep `no_std` compatibility: `#![no_std]` is unconditional and `std` is an optional feature.
- Respect feature gates (`hip`, `small`, `tiny`, `bytes`, `str`, `cstr`, `osstr`, `path`, `serde`, `bstr`, `borsh`, `std`); check with:
  - `cargo test --all-features`
  - `cargo test --no-default-features --features str,small --test feature_replace`
  - `cargo check --no-default-features --lib`
  - `cargo check --target thumbv6m-none-eabi --no-default-features --features bytes,str,cstr,bstr,small,hip,tiny`
  - `cargo check --target wasm32-unknown-unknown --all-features`
- Formatting and linting:
  - `cargo fmt --all --check`
  - `cargo clippy --all-features -- -D warnings` (blocking in releases)
  - `cargo clippy --target x86_64-pc-windows-msvc --all-features -- -D warnings` (Windows-only code; type-checks from Linux, blocking in releases)
  - `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features`
- Unsafe code, pointer provenance, panic/unwind safety, and cross-platform (Windows WTF-8/Unix/32-bit/no-atomics) behavior are important. Prefer `core::mem::DropGuard` for simple cleanup guards when equally efficient; add panic-path tests that run under Miri.
- Miri (strict provenance):
  - `MIRIFLAGS="-Zmiri-strict-provenance" cargo +nightly miri test --all-features --lib`
  - See `.github/workflows/miri.yml` for CI targets.
- Loom:
  - `RUSTFLAGS="--cfg loom" cargo test --release --all-features --features loom --lib loom_threads::`

## Documentation

- Public items require rustdoc (the crate warns on `missing_docs`). Document contracts accurately, especially `# Safety`, `# Panics`, `# Errors`, ownership/copy behavior, feature gates, and platform limits; update docs whenever behavior changes.
- Module-level docs and examples are part of the test suite; keep doctests compiling and run `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features`.
- Doctests assume the default features: CI runs them with the defaults and with `--all-features`, and examples may use any default type (e.g. the crate-root `HipStr`). They are not expected to pass with narrower feature sets (`cargo test --doc --no-default-features --features str,small` fails on the missing aliases, by design); those builds are covered by `cargo hack check`, the `cargo hack doc` sweep, and the `feature_replace` tests. Do not add per-example `#[cfg]` wrappers.
- `README.md`'s Rust examples run as doctests (`ReadmeDoctests` in `src/lib.rs`, default features); the README itself stays separate from the crate docs.
- Cross-feature doc links use the helpers in `src/doc_links.rs` so restricted feature sets link to docs.rs instead of breaking. Check docs with `cargo hack doc --lib --no-deps --no-dev-deps --feature-powerset --depth 2 --exclude-features loom` (the 80 feature-combination sweep) when touching docs or feature gates.
- Keep `README.md`, `CHANGELOG.md`, `MIGRATION.md`, and `compat/LEDGER.md`/`compat/UNSTABLE.md` consistent with the code and generated via `python3 compat/ledger.py --write` where applicable.

## Compatibility ledgers

- `compat/ledger.py` checks std method and trait parity against nightly rustdoc JSON:
  - `cargo +nightly rustdoc --all-features --lib -- -Zunstable-options --output-format json`
  - `python3 compat/ledger.py`
  - `python3 compat/ledger.py --traits`
  - Regenerate after intentional changes with `python3 compat/ledger.py --write`.
- Keep `CHANGELOG.md` (`[Unreleased]` during development), `MIGRATION.md`, and rustdoc contracts in sync with behavior changes.

## Releases and branches

- Releases are triggered by pushing an **annotated** version tag (`x.y.z` / `x.y.z-alpha.n`); `.github/workflows/release.yml` verifies, runs Miri, and publishes via crates.io trusted publishing. Do not run local `cargo publish`.
- Tag commits must be on `main` or a `release-*` branch.
- Maintenance branches are named both `release-x` (major line) and `release-x.y` (minor line), e.g. `release-0` and `release-0.9`; from 1.0 onward keep `release-x` alongside `release-x.y`. Create them from the latest active patch tag and apply workflow hardening.
- Pre-release/alphas should be yanked only when requested.
- Do not rewrite or move existing release tags; use a new branch/commit for backports.

## Planning files

- `.plans/` is git-excluded and holds review notes and action plans; keep larger review artifacts there rather than in the published tree.
- Avoid committing scratch files, build output, or unused configuration files.
