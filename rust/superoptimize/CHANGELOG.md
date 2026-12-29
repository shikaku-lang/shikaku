# Changelog

## Unreleased

### Added

- Prove the cost and disclosure policy and the minimum over a supplied
  candidate list in Lean. Check the emitted negation on all eleven
  profiles, mixing on Thumbv7-M and pi32v2, and gain on pi32v2.
- Measure Armv7-A (A32), Thumbv7-M (Thumb-2), i686, and RV32I. Widen
  the sum on Thumbv7-M when either operand must stay secret. Reject
  constant-time gain on RV32I until we can account for its helpers.
- Optimize `i32::saturating_add` and a widened `i32` times `u8` gain
  followed by a seven-bit shift and saturation to `i32`. Both operations
  accept `constant_time` with either or both inputs marked `#[public]`.
- Optimize `i32::saturating_neg()` for size or static instruction count
  with a constant-time trace model on each of the eleven target profiles.

### Changed

- Warn against production use, especially for cryptography, and
  explain which parts of the optimizer the Lean proofs cover.
- Select the winning expression per target when costs differ. In
  particular, Thumbv7E-M can keep its native saturating subtraction.

## 0.0.1 - 2026-12-29

### Added

- Search for equivalent implementations of saturating absolute value and
  consecutive signed right shifts. Choose size or static instruction count
  across seven target profiles, or use `none` to compare the original.
- Filter candidates by a model of secret-dependent control flow and memory
  addresses with `constant_time` and optional `#[public]` inputs.
