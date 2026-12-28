# Does the generated Rust agree with the quota bytecode?

With 90 bytes used and a limit of 100, requesting 10 bytes must succeed
and requesting 11 must fail. What if adding the request takes 65 bits?
The [policy](../../examples/quota.shk) compares the mathematical sum
with the limit. The [generated Rust](../../rust/tests/fixtures/quota.rs)
widens both operands to `u128` before adding them.

[`QuotaProof.agrees`](QuotaProof.lean) relates two executions for every
triple of `u64` values in entry order.

- Charon reads the Rust fixture through rustc. [Aeneas](https://github.com/AeneasVerif/aeneas)
  translates the result into a Lean function, `quota.allowed`. The
  notation `f ⦃ b => P b ⦄` requires `f` to return normally with a
  value `b` satisfying `P`. A panic or divergence cannot satisfy it.
- Here `P b` says that Shikaku's finite VM returns `some b` on the
  [twelve literal bytes](../../lean/Shikaku/Quota.lean) at budget four.
  The existing theorem `Quota.finite_decision` reduces that execution
  to the comparison in `Nat`.

The first proof step evaluates all three checked array reads. Aeneas's
`step` then uses the addition rule to show the sum fits and to identify
its exact value. Even the largest sum, `2 * (2^64 - 1)`, fits in 128 bits.
The two comparisons now have the same operands.

## Reproduce the proof

The [CI workflow](../../.github/workflows/ci.yml) has two independent
jobs. The regular Lean job regenerates the Rust fixture with Shikaku's
compiler and compares it byte for byte. The `aeneas` job translates that
same fixture on every run. The translation lives under `.lake/`.

Run these commands from `tests/aeneas/` on x86-64 Linux with rustup and
the Lean version in [lean-toolchain](lean-toolchain). The release bundles
Charon, Aeneas, the compiled Lean backend, and its dependency manifest.
This separate Lake project builds the existing Shikaku modules from source
without changing the compiler's toolchain or build directory.

```sh
release=nightly-2026.12.28-f06cd91
mkdir -p .lake/aeneas .lake/generated
curl -fsSL "https://github.com/AeneasVerif/aeneas/releases/download/$release/aeneas-linux-x86_64.tar.gz" -o .lake/aeneas.tar.gz
echo '5f48a52ba54ebfc883ecdfecf9062aed2c29c5919e149b7cbe260cccecc29d3d  .lake/aeneas.tar.gz' | sha256sum --check
tar -xzf .lake/aeneas.tar.gz -C .lake/aeneas
export PATH="$PWD/.lake/aeneas:$PATH"
toolchain=$(charon toolchain-version)
rustup toolchain install "$toolchain" --profile minimal --no-self-update
export RUSTUP_TOOLCHAIN="$toolchain"
```

Translate the fixture as a crate so there is no hand-written Rust adapter.

```sh
charon rustc --preset=aeneas --sysroot=default --error-on-warnings --dest-file=.lake/quota.llbc -- \
  --crate-name quota --edition=2024 --crate-type=lib ../../rust/tests/fixtures/quota.rs
aeneas -backend lean -warnings-as-errors -checks -dest .lake/generated .lake/quota.llbc
```

Fetch only the Mathlib dependencies of Aeneas. Compile the generated
module against the bundled backend, then check the proof and its axioms.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Aeneas
lake build Shikaku.Quota
lake env lean -DwarningAsError=true -R .lake/generated -o .lake/build/lib/lean/Quota.olean .lake/generated/Quota.lean
lake env lean -DwarningAsError=true QuotaProof.lean
```

As a negative control, translate a scratch copy of the Rust fixture with
`<=` changed to `<`. Lean must then prove that the two comparisons agree,
which fails when the sum equals the limit. Regenerate from the original
fixture before checking again.

## What remains trusted?

The theorem covers the translation of this one function. Connecting it
to Rust relies on rustc, Charon, Aeneas, and the library models. The
fixture comparison is a regression test for the printer. The proof does
not verify the printer in general, native code generation, or the host's
choice of facts. The [Kani harness](../../rust/tests/quota.rs) separately
checks the generated Rust and the Rust interpreter against a widened sum.
