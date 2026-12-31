# Changelog

## Unreleased

### Added

- Synthesize three-input Boolean functions with `boolean::synthesize`.
  Use the 512-byte table for overflow tests and conditional selection
  on all eleven profiles. Lean proves correctness and minimum update
  counts for the entire table under the two-writable-register model.

- Optimize clamped products of an `i32` and a signed Q15 or Q31
  coefficient. Check the emitted functions on all eleven profiles,
  including the fixed-count loops on Thumb-1 and RV32I.
- Optimize `i32::saturating_sub` on all eleven profiles. Check secret
  operands against the trace policy and prove that the three-gate
  overflow minimum also applies to subtraction.
- Run the allocation-free search directly through `Optimizer` and
  check a recipe with `Request::verify` in constant expressions.
  Disable default features to omit the procedural macro. Existing
  attribute users get the `derive` feature by default.
- Check the chosen recipe at compile time against the full profile,
  objective, and disclosure policy. Verify a shift's carry-preserving
  count before converting it to a legal Rust immediate.
- Prove that signed overflow needs three binary Boolean gates given
  the three sign bits. Lean checks an offline `shikaku-sat` refutation.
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
  addition, subtraction, and scaling on all eleven profiles with Shikaku bit patterns
  and Lean return-value proofs. Prove that the compiled patterns
  agree with their checked source on every input byte string.

### Changed

- Encode synthesized masks as typed register updates. Check the emitted
  sign bit on all eight sign triples. Measure every arithmetic alternative
  with the attribute's emitter, including losing recipes.
- Discourage specialization of `constant_time` free functions with
  `#[inline(never)]` and a retained function pointer. Check a linked
  Thumb-1 caller with a constant public operand, including under LTO.
- Separate `superoptimize-core` and `superoptimize-derive`. Compile the
  cost and shift predicates ahead of time to readable Rust. Use the
  generated predicates for search and certificate checking. Keep the
  opcode listings in the VM comparison tests.
- Document the risks of production use, especially for cryptography,
  and explain which parts of the optimizer the Lean proofs cover.
- Select the winning expression per target when costs differ. In
  particular, Thumbv7E-M can keep its native saturating subtraction.

### Fixed

- Reject rewrites when a macro-generated operand names a different
  binding with the same spelling. This could reverse a subtraction
  or replace a square with a product.
- Reject `constant_time` when Cargo's target triple differs from the
  measured profile, including Thumbv8-M targets that matched Thumbv7-M
  or Thumbv7E-M. Ordinary optimization remains available on other triples.

## 0.0.1 - 2026-12-29

### Added

- Search for equivalent implementations of saturating absolute value and
  consecutive signed right shifts. Choose size or static instruction count
  across seven target profiles, or use `none` to compare the original.
- Filter candidates by a model of secret-dependent control flow and memory
  addresses with `constant_time` and optional `#[public]` inputs.
