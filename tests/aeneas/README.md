# Which Rust functions agree with the finite VM?

Four proofs cover generated Rust. We check the quota with
both packed words and named records, and two optimizer methods. For
each one, the proposition requires the translated Rust to return
normally with the VM's decision on every input of the given types.
We also check how the Rust interpreter reads a completed stack.

## Is a denial an error?

A single `false` on the stack means denial. An empty stack, a lone
integer, or a second value beneath that `false` means failure.
[VmProof.finish](VmProof.lean) checks the production finalizer on
every stack, including the precise Rust errors.
[VmProof.agrees](VmProof.lean) relates its answer to
[`executeFinite`](../../lean/Shikaku/Preparation.lean) **given
corresponding final stacks**. See the [audit](AUDIT.md) for the
assumptions and the remaining work on the instruction loop.

## Does a request fit the remaining quota?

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

[`QuotaProof.fits`](QuotaProof.lean) checks the [standalone method](../../rust/tests/fixtures/quota_aot.rs)
against the same four-step execution. It reads `q.used`, `q.request`,
and `q.limit` directly. Swapping the request and limit would change
the answer, even if the method still compiled and the sum still fit.

## Which candidate can the optimizer accept?

Consider a size limit of 20 bytes. A 20-byte candidate that branches
on the input meets the inclusive cost bound. If the request requires
a fixed trace for a secret input, it must still fail. Marking the input
public admits this candidate, provided the trace is known. An unknown
trace still fails.

[OptimizerProof.fits](OptimizerProof.lean) relates the
[actual Rust method](../../rust/superoptimize-core/src/policy.rs)
to [Policy.run](../../lean/superoptimize/Policy.lean). The two sides
receive the same three words and five flags. Rust accesses named
fields and can return early. The finite VM reads slots and spends
25 steps. The theorem covers every limit, including zero, so it
applies to the original search and to subsequent checks against the
proposed winner's score.

## Why prove a shift rule for counts larger than 32?

[The Rust method](../../rust/superoptimize-core/src/checker.rs) takes
three records with three `u64` fields apiece. Each sum must retain
the carry out of bit 63. A wrapping sum of `u64::MAX` and 1 would
incorrectly match a proposed count of zero if the registers line up.

[OptimizerProof.replaces](OptimizerProof.lean) compares the Aeneas
translation with [ShiftRule.run](../../lean/superoptimize/ShiftRule.lean)
at budget 30 for **all nine words**. The addition in the generated
Rust must succeed in `u128` and agree with addition in `Nat`.

For decoded pi32v2 shifts, [`ShiftRule.runDecoded`](../../lean/superoptimize/pi32v2/Shift.lean)
applies `ShiftRule.run` to those nine words in entry order. The host
must supply effective counts, including 32 for field zero. The Aeneas
and ISA projects check separate theorems with this shared interface.
When the translated method returns true on these inputs, its
postcondition gives the hypothesis of `ShiftRule.run_sound`. The
replacement therefore preserves all registers and flags at exit.

## What remains trusted?

These are function-specific proofs. A bug in the printer that changes the
answer of a translated function should break the corresponding
proof, even after regeneration. They rely on rustc's frontend, Charon,
Aeneas, and its models of Rust operations. They do not verify the
general printer, the rest of the Rust VM, the macro's search loop, the supplied
costs, later code generation, or hardware timing. Axiom checks reject
proofs that introduce additional assumptions.

## Reproduce the proofs

The [CI workflow](../../.github/workflows/ci.yml) has two independent
jobs. The regular Lean job regenerates each Rust module with Shikaku's
compiler and compares it byte for byte. The `aeneas` job translates those
same modules on every run. The translation lives under `.lake/`.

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

Translate each source file as its own crate without a handwritten adapter.
For the interpreter, start from `finish` and include the implementation
of `Option::copied` used by `Stack::pop`.

```sh
charon rustc --preset=aeneas --sysroot=default --error-on-warnings --dest-file=.lake/quota.llbc -- \
  --crate-name quota --edition=2024 --crate-type=lib ../../rust/tests/fixtures/quota.rs
charon rustc --preset=aeneas --sysroot=default --error-on-warnings --dest-file=.lake/quota_aot.llbc -- \
  --crate-name quota_aot --edition=2024 --crate-type=lib ../../rust/tests/fixtures/quota_aot.rs
charon rustc --preset=aeneas --sysroot=default --error-on-warnings --dest-file=.lake/cost_policy.llbc -- \
  --crate-name cost_policy --edition=2024 --crate-type=lib ../../rust/superoptimize-core/src/policy.rs
charon rustc --preset=aeneas --sysroot=default --error-on-warnings --dest-file=.lake/shift_check.llbc -- \
  --crate-name shift_check --edition=2024 --crate-type=lib ../../rust/superoptimize-core/src/checker.rs
for crate in quota quota_aot cost_policy shift_check; do
  aeneas -backend lean -warnings-as-errors -checks -dest .lake/generated ".lake/$crate.llbc"
done
charon rustc --preset=aeneas --sysroot=default --error-on-warnings \
  --start-from crate::finish --include 'core::option::_::copied' \
  --dest-file=.lake/vm.llbc -- --crate-name vm --edition=2024 \
  --crate-type=lib ../../rust/src/lib.rs
aeneas -backend lean -warnings-as-errors -checks -strict-joins \
  -dest .lake/generated .lake/vm.llbc
```

Fetch only the Mathlib dependencies of Aeneas. Compile the generated
modules against the bundled backend, then check the proofs and their axioms.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Aeneas
lake build Shikaku.Quota Rules
for module in Quota QuotaAot CostPolicy ShiftCheck Vm; do
  lake env lean -DwarningAsError=true -R .lake/generated \
    -o ".lake/build/lib/lean/$module.olean" ".lake/generated/$module.lean"
done
lake env lean -DwarningAsError=true QuotaProof.lean
lake env lean -DwarningAsError=true OptimizerProof.lean
lake env lean -DwarningAsError=true VmProof.lean
```

## How can I check that a wrong predicate fails?

Translate a scratch copy of one Rust file, with the same crate name
and one change. Check the corresponding proof against that translation.
Regenerate from the original source afterward.

| Change | Counterexample |
| --- | --- |
| Replace `<=` with `<` in the quota | 90 used plus 10 requested meets a limit of 100 exactly. |
| Compare bytes with `<` in `fits` | A 20-byte implementation fits a size bound of 20. |
| Accept sign fill at a sum of 31 in `replaces` | With matching registers, counts 15 and 16 cannot justify a replacement count of 32. |
| Change `stack.len != 1` to `stack.len > 1` in `finish` | An empty stack must return `InvalidResult`, even though popping it would yield `StackUnderflow`. |

The [quota harness](../../rust/tests/quota.rs) also checks the generated
Rust and the Rust interpreter against a widened sum.
