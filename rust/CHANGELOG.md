# Changelog

Notable changes to the `shikaku` crate follow
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

### Changed

- `Program::evaluate` now checks all required input table lengths before
  executing the first instruction. A short table still returns
  `MissingInput`, and an insufficient budget still takes precedence.

## 0.1.1 (2026-12-23)

### Added

- Enable `ffi` to validate and evaluate policies from C without an
  allocator. The [C interface](FFI.md) reports errors separately from
  policy denials and includes a generated header. Enable `std` as well
  to build a standalone host library.
- Kani checks for panics in individual VM instructions at every stack
  depth and during final result extraction.
- A Kani comparison between the VM and generated Rust for every input
  to the fixed ShellGuard status policy.

## 0.1.0 (2026-12-22)

Initial release.
