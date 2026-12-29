# Changelog

## Unreleased

### Added

- Optimize `i32::saturating_add` and signed fixed-point scaling.
  The scaling expression multiplies `x: i32` by `factor: u8` in
  `i64`, shifts right by seven, and saturates to `i32`. This gives
  a multiplier of `factor / 128` with rounding toward negative infinity.
  Both operations support `constant_time` with either, both, or neither
  input marked `#[public]`.
- Optimize `i32::saturating_neg()` for size or static instruction count
  with a constant-time trace model on each of the eleven target profiles.
- Measure Armv7-A (A32), Thumbv7-M (Thumb-2), i686, and RV32I. Widen
  the sum on Thumbv7-M when either operand must stay secret. On RV32I,
  use signed averages for `constant_time` scaling to avoid calls to
  multiplication helpers with unknown traces.
- Prove the cost and disclosure policy and the minimum over a supplied
  candidate list in Lean. Check isolated functions for negation,
  addition, and scaling on all eleven profiles with Shikaku bit patterns
  and Lean return-value proofs. Prove that the compiled patterns
  agree with their checked source on every input byte string.

### Changed

- Document the risks of production use, especially for cryptography,
  and explain which parts of the optimizer the Lean proofs cover.
- Select the winning expression per target when costs differ. In
  particular, Thumbv7E-M can keep its native saturating subtraction.

## 0.0.1 - 2026-12-29

### Added

- Search for equivalent implementations of saturating absolute value and
  consecutive signed right shifts. Choose size or static instruction count
  across seven target profiles, or use `none` to compare the original.
- Filter candidates by a model of secret-dependent control flow and memory
  addresses with `constant_time` and optional `#[public]` inputs.
