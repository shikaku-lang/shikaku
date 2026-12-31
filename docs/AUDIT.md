# Auditing a Shikaku proof

An audit asks whether the theorem Lean checked says what we need
about the program we run. Start with the rule in ordinary language.
Then follow it from the inputs the host supplies to the decision the
host acts on.

## How far does a theorem take us?

Read the hypotheses first. A theorem about a typed expression can
tell us what its instructions compute. To apply it to a file, we
also need to know which expression the parser produced. To apply it
to a request, we need to know which facts reached those instructions.

For a first encounter with Lean, [run a theorem's examples](LEAN.md#ask-lean)
and [match each requirement to the proposition](LEAN.md#read-a-policy-as-a-proposition)
before auditing the proof. For the Rust side, [run both implementations](THREE-WAYS.md).

## Follow a grant from a rule to its bytes

Count the start tick as the first tick of a grant's lifetime. A grant
lasting one tick works only at its start. A grant lasting zero ticks
never works. [Time.lean](../lean/Shikaku/Time.lean) proves that the
age check accepts exactly the ticks from the start up to, but
excluding, the expiration tick.
[Grant.lean](../lean/Shikaku/Grant.lean) connects the rule to the
exact bytes you can run. Which parts of that argument carry over
to other scalar programs?

- [`compileSource_correct`](../lean/Shikaku/Frontend.lean) starts with a successful
  text compilation. The emitted program validates and, given total facts
  and enough budget, computes the value of the tree returned by `parse`.
  You still need to review whether the parser reads the syntax as intended.
- [`validation_iff`](../lean/Shikaku/Validation.lean) starts with *any bytes*.
  With total facts, a result exists exactly when validation passes and
  the budget covers the instruction count. A result of `some false` counts
  as successful execution. A missing result does not.
- [`preparation_iff`](../lean/Shikaku/Preparation.lean) covers decoded
  programs with finite tables. A decision requires validation, sufficient
  budget, and every referenced input slot. These checks also suffice. Compare
  `executeFinite`, which tries each lookup, with `executeFinite_eq`,
  which justifies checking all three table lengths up front.

The [witness experiments](WITNESSES.md) ask what happens when we leave
an output open. [`Grant.shortest_spec`](../lean/Shikaku/Grant.lean) checks
the proposed lifetime formula for all natural numbers, independently of
the search that suggested it. In the [compiler](../lean/Shikaku/Compiler.lean),
`Emits.sound` checks every derivation directly against the Lean VM.
`emits_iff` identifies the unique instruction list. In the separate
[migration check](../lean/Shikaku/ScalarWitness.lean), compare `source_eq`
with `driver_agrees`. The scalar paths agree even on errors, while
the driver also supports marker 02 and can accept additional sources.

The parser can reject instruction 1,025 before the assembler runs.
[`checkAssemblyLimits`](../lean/Check.lean) builds typed trees directly
to test both emitters at 1,024 and 1,025 instructions and at 32 and 33
stack slots. [`mixedGrant`](../lean/CheckBytes.lean) checks the exact
marker 02 bytes when a length check leaves a flag on the stack while
the scalar grant runs.

For [the quota](../examples/quota.shk), read
[`Quota.finite_decision`](../lean/Shikaku/Quota.lean). Check that the
specification converts each word to a natural number **before** adding.
Converting a wrapped sum afterward would specify the wrong answer for
`MAX + 1 <= MAX`. The theorem starts with the literal bytes. The
[frontend tests](../lean/Check.lean) check the source against those bytes.

Repeat the exercise with [the narrow quota](../examples/narrow.shk)
and [`Widths.quota_decision`](../lean/Shikaku/Widths.lean). The sum
alone does not decide the answer. Try 16, 0, and 16: the first word
is outside its four-bit range even though the sum equals the limit.
The theorem concerns three host words and a budget of 16 instructions.

For the general argument, read `Widths.guard_value` to see how an
in-range word determines a unique bounded value. Compare
`Widths.erase_correct` and `Widths.entry_iff`. The former relates
operations on those values to operations on full words. The latter
assumes successful assembly, enough budget, and complete tables.
Execution grants exactly when every selector and width check passes
and the predicate grants on the bounded values. Inspect the
[layout](../lean/Shikaku/Surface.lean) separately: these proofs
do not establish that the parser or type checker assigned the right
width to each slot. Compare the [instruction and stack calculations](ARITHMETIC.md#narrow-inputs)
with `Widths.protect_length` and `Widths.protect_stack`.

For a word literal, read [`Op.roundtrip`](../lean/Shikaku/Wire.lean).
Encoding 255 takes two bytes, but 256 takes ten. In either case,
decoding the instruction followed by any suffix is equivalent to
decoding the suffix and prepending that instruction on success.
This also covers a suffix that fails to decode. Each literal costs
one instruction regardless of width.

## Check the byte input model

Start with [RFC 0002](../rfcs/0002-byte-inputs.md). An expected
fingerprint has exactly 32 bytes. A candidate with one extra byte
must compare unequal. A candidate with 65 bytes exceeds the bound
and must produce **no decision**, even under negation.

Read [`Bytes.fingerprint_decision`](../lean/Shikaku/Bytes.lean)
in both directions. A Boolean result implies the two slots exist,
their lengths satisfy the contracts, and the caller supplied at least
three instructions and 32 byte pairs. Conversely, those conditions
suffice for a decision. Compare `oversized`: even a function that
ignores its Boolean argument and returns true cannot change that
length error into a grant when applied with `Except.map`.

Follow the proof back to three separate checks:

- `admit_erasure` recovers the original bytes. `View.len_eq` lets
  `fits_iff` use the actual payload length in the upload window.
- `equal_iff` compares complete sequences. `measured_le` bounds
  the pairs inspected by the smaller declared maximum.
- [`totalCharge_eq`](../lean/Shikaku/ByteCost.lean) checks the sum
  of the reservations against natural arithmetic. Two charges of
  `2^63` must fail validation, not give a zero cost.

Now follow a marker 02 program from wire bytes to a decision.
[The decoder](../lean/Shikaku/ByteWire.lean) proves that decoding an
encoded table preserves every contract and the suffix. The
[verifier](../lean/Shikaku/ByteVM.lean) groups loads with their consumer.
The intermediate depth still counts. `runLeaves_shape` proves that
changing fact values preserves failure or the exact peak. For every
validated program, `Validated.admission_iff` characterizes the calls
that get a Boolean in terms of both budgets, coverage, and lengths.
`Validated.accounting` counts the original instructions in each group
and bounds the logical work of all comparisons by the reservation,
including when the policy denies. `compileProgram_scalar` proves that
automatic format selection preserves every successful scalar compilation.

After `lake build`, run these checks from `lean/`.

```sh
lake env lean -DwarningAsError=true --run Check.lean
lake env lean -DwarningAsError=true --run CheckBytes.lean
lake env lean -DwarningAsError=true --run CheckInterface.lean
```

Follow `len(upl.payload)` in [the upload window](../examples/upload-window.shk).
The reference evaluator substitutes a literal after admitting the payload.
The compiler emits a load and a length instruction before it knows the
payload. What makes these two paths agree?

1. [`decode_encode_of_valid`](../lean/Shikaku/ByteWire.lean) recovers
   the original rows and instructions from a successfully decoded file
   whose contract count fits. [`validate_encoded`](../lean/Shikaku/ByteVM.lean)
   connects those instructions to the verifier's groups.
2. [`emitPlan_correct`](../lean/Shikaku/ByteLower.lean) resolves each
   group on the same snapshot as the reference evaluator. It recovers
   exactly the scalar instructions for the specialized plan, with any
   following code. `lower_correct` adds the selector and width guards.
   The existing scalar proof now determines the answer.
3. Read [`Bytes.Preserves` and `Bytes.assemble_correct`](../lean/Shikaku/ByteCorrect.lean)
   together. Given successful assembly, the file validates and retains
   every contract. For **every** call the VM first checks its budgets
   and scalar table requirements. After those checks, its result equals
   `Checked.eval` on the same inputs. An empty payload contributes zero
   to the comparison. A missing payload stops the call, even if an
   earlier row has an invalid length.

Check the [interface vector](INTERFACE.md#a-test-vector) separately
since the bytecode formats omit names.

From `rust/`, run the [byte tests](../rust/tests/byte_inputs.rs) and
[Kani checks](../rust/src/bytes/proofs.rs) with Kani 0.69.0.

```sh
cargo test --locked --test byte_inputs
RUSTFLAGS="-Zmir-opt-level=3" cargo kani --harness byte_ --output-format terse --solver minisat
```

The checks cover one byte instruction over symbolic stack shapes,
the charge for a pair of contracts with an arbitrary previous total,
and comparisons over all prefixes of two symbolic two-byte buffers.
These bounds describe the harnesses. They give no native timing or
memory bound for a host.

## Check binary patterns

Follow [the frame](BINARY.md) through the compiler. The outer pattern
reserves the last byte. An input of `01 20 FF` thus reaches the inner
pattern as just `20`.

1. [`cut_eq_some_iff`](../lean/Shikaku/Binary.lean) identifies the three
   parts by their concatenation and the lengths of the ends. The reader
   operates on a single part. [`span_iff` and `window_bounds`](../lean/Shikaku/PatternEval.lean)
   establish its bounds, including the nine-byte case.
2. [`extract_spec` and `recognize_eq`](../lean/Shikaku/PatternProof.lean)
   show that a bounded read yields the same unsigned value as taking
   those bits from the whole view. Substituting the latter throughout
   recognition preserves all bindings and mismatches.
3. Read `compile_named` and `compile_core` in the same file. Each
   assumes a successful frontend result and compilation. In
   [`assemble_outcome`](../lean/Shikaku/PatternVM.lean), find the
   separate validation of the original decision stream with the
   derived contracts. `assemble_mismatch_iff` isolates the recognition
   error after admission. `assemble_decision` recovers the captured
   words and views used to obtain a Boolean, including a denial.
4. [`recognize_keys` and `recognize_lengths`](../lean/Shikaku/PatternKeys.lean)
   prove that successful recognition on admitted host bytes fills each
   local view once, at a fresh address, with a length that satisfies its
   inferred contract. This holds even when the next split reads a
   bounded remainder. [`eval_views`](../lean/Shikaku/SourceViews.lean)
   relates the reference evaluator's substitutions to the VM's tables.
5. [`Pattern.assemble_correct`](../lean/Shikaku/ByteCorrect.lean)
   applies the same decision proof as marker 02. The extra read budget
   is checked up front. A mismatch gives a recognition error, even under
   negation. After a match, checking the derived contracts cannot add a
   new failure. `compileProgram_named_bytes` and `compileProgram_core_bytes`
   connect both formats to the compiler driver.
6. Compare `Validated.terminates`, `Validated.admission_iff`, and
   `Validated.accounting` with the [independent sums](../lean/Shikaku/PatternCost.lean)
   over field widths, byte offsets, and decision instructions.

The driver theorems assume a successful frontend result and compilation.
Budget thresholds and scalar input requirements come from the validated
file. Correct elaboration of arbitrary source and general equivalence of
the Rust and Lean VMs remain open. The read bound counts logical field
windows. Native timing is a separate question.

Run the model, named type checks, and compiled examples from `lean/`.

```sh
lake env lean -DwarningAsError=true CheckBinary.lean
lake env lean -DwarningAsError=true --run CheckNamedPatterns.lean
lake env lean -DwarningAsError=true --run CheckPatterns.lean
```

Then [run the Rust comparisons](BINARY.md#run-the-examples) against
those files. The independent extraction test covers every starting
bit offset at every width from 1 through 64.

For a 64-bit field starting four bits into the view, run the
[extraction harness](../rust/src/patterns.rs) from `rust/`.

```sh
RUSTFLAGS="-Zmir-opt-level=3" cargo kani --harness pattern_nine_bytes --output-format terse --solver minisat
```

Kani varies all nine bytes and the length of the supplied prefix.
The full view must yield the high eight bytes shifted left four bits
with the high nibble of the ninth byte appended. Every shorter view
must fail, including an eight-byte view backed by the full array.

## Review the status policy

In [Status.lean](../lean/Shikaku/Status.lean), `decision_iff` says, for **every**
grant `g`, request `q`, and sample `t`:

```lean
check g q t = some true ↔ allowed g q t
```

Read [`allowed`](../lean/Shikaku/Reference.lean) first. Do you agree that
the required reader is distinct from the owner? Are both intervals
half-open? Is the host really providing the original binding and fresh
revocation state? The kernel cannot choose those requirements.

Next read `check`. It calls `execute` on a literal byte list with budget
34. It does not call `allowed`. The forward implication rules out false
grants. The reverse implication rules out a machine that always denies.
`check_exact` also rules out a crash on the modeled total inputs.
`Status.assembled` connects the bytes to the compiler. Check both
the binding table and the `entry` block in the
[named policy](../examples/status.shk). Compare the expanded
requirements with the [core policy](../examples/status.core.shk).
[`Surface.conjoin_iff`](../lean/Shikaku/Surface.lean) proves the meaning
of a nonempty list of typed requirements. It assumes those requirements
have already been resolved. The byte comparisons in `Check.lean` test
that resolution for the example.

For [the caveat](ENUMS.md), inspect `Surface.checkCoverage_iff` on the
original lists of names and `Surface.select_correct` on the ordered
list of typed bodies. Check the gap between those statements in
[`lowerCases`](../lean/Shikaku/Surface.lean): resolving the right
name to the right body and slot is still a compiler obligation.
`CaveatExample.checked` proves the decision for a fixed byte sequence.
CI compares the compiler's output to that sequence and checks the host's
handling of unknown wire tags [in Rust](../rust/tests/caveat.rs).

For [the lease](GENERICS.md), inspect [the inference theorems](../lean/Shikaku/Surface/Infer.lean).
They start from two lists of type trees, before layout. After a successful
match, every parameter is bound and substitution reconstructs the entire
argument list. [`Record.project_subst`](../lean/Shikaku/Surface/Project.lean)
requires correct arity and a well-scoped field. It covers one projection,
not all of name resolution. [`Lease.checked`](../lean/Shikaku/Lease.lean)
starts at the other end, with ten fixed bytes and two word slots.
[The frontend tests](../lean/Check.lean) and [the Rust host](../rust/tests/lease.rs)
check the connection to the file. Try changing only the second resource
type to `WindowId`: the error must occur before the IDs disappear.

## Reproduce the checks

Run all commands below from [`lean/`](../lean/) with the pinned toolchain.
Review the sources before building. The Linux release used by CI includes the
checker and exporter binaries. If Elan does not provide their command
names directly, `lake env` adds the toolchain's bin directory.

```sh
lake build
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Shikaku
lake env lean -DwarningAsError=true Audit.lean
```

Lean tactics construct proof terms. The kernel checks that each term
has the claimed type. The replay checks the compiled project modules
again with **the same kernel**. [Audit.lean](../lean/Audit.lean) prints the
main statements and axiom dependencies. It checks the transitive axiom
dependencies of declarations in the imported Shikaku modules, including
private helpers. It permits only:

- `propext`: logically equivalent propositions are equal.
- `Classical.choice`: a nonempty type has a chosen inhabitant.
- `Quot.sound`: related values map to equal elements of a quotient.

A placeholder such as `sorry` introduces `sorryAx` and is not allowed.
This audit does not inspect the executable behavior of the file driver,
the test runner, or Rust.

## A second implementation

Export the selected theorems and their dependencies. Nanoda is a proof
checker written in Rust. The configuration rejects other axioms. This
checks the exported terms without relying on Lean's kernel to judge them.

```sh
LEAN_ABORT_ON_PANIC=1 lake env leanexport Shikaku -- \
  Shikaku.validAt64_eq Shikaku.bytecode_correct Shikaku.compileSource_correct \
  Shikaku.ScalarWitness.build Shikaku.ScalarWitness.Emits.sound \
  Shikaku.ScalarWitness.Emits.unique Shikaku.ScalarWitness.emits_iff \
  Shikaku.ScalarWitness.build_eq Shikaku.ScalarWitness.assemble_eq \
  Shikaku.ScalarWitness.source_eq Shikaku.ScalarWitness.driver_agrees \
  Shikaku.Quota.fits_iff Shikaku.Quota.fits64_iff Shikaku.Quota.lower_eq \
  Shikaku.Quota.assembled Shikaku.Quota.decision Shikaku.Quota.finite_decision Shikaku.Quota.window_eq_sum \
  Shikaku.Widths.guard_iff Shikaku.Widths.guard_value Shikaku.Widths.protect_iff \
  Shikaku.Widths.entry_iff Shikaku.Widths.erase_correct Shikaku.Widths.protect_length \
  Shikaku.Widths.protect_stack Shikaku.Widths.quota_decision \
  Shikaku.Bytes.admit_erasure Shikaku.Bytes.View.length_le Shikaku.Bytes.View.len_eq \
  Shikaku.Bytes.fits_iff Shikaku.Bytes.equal_iff Shikaku.Bytes.measured_le \
  Shikaku.Bytes.totalCharge_eq Shikaku.Bytes.totalCharge_none_iff \
  Shikaku.Bytes.preparePair_iff Shikaku.Bytes.fingerprint_decision Shikaku.Bytes.oversized \
  Shikaku.Bytes.rows_roundtrip Shikaku.Bytes.runLeaves_shape Shikaku.Bytes.Validated.terminates \
  Shikaku.Bytes.Validated.admission_iff Shikaku.Bytes.assemble_valid \
  Shikaku.Bytes.Validated.accounting Shikaku.compileProgram_scalar \
  BinaryPatterns.cut_eq_some_iff BinaryPatterns.cut_length \
  BinaryPatterns.sound BinaryPatterns.complete \
  BinaryPatterns.unique BinaryPatterns.unique_input \
  Shikaku.Pattern.span_iff Shikaku.Pattern.window_bounds \
  Shikaku.Pattern.extract_spec Shikaku.Pattern.substitute_eval \
  Shikaku.Pattern.roundtrip Shikaku.Pattern.assemble_valid \
  Shikaku.Pattern.assemble_recognition Shikaku.Pattern.Validated.admission_iff \
  Shikaku.Pattern.Validated.terminates Shikaku.Pattern.overlay_lookup \
  Shikaku.Pattern.Validated.accounting Shikaku.Pattern.check_counts \
  Shikaku.Pattern.assemble_outcome Shikaku.Pattern.assemble_mismatch_iff \
  Shikaku.Pattern.Captures.total Shikaku.Pattern.assemble_decision \
  Shikaku.Pattern.recognize_eq Shikaku.Pattern.compiled_patterns \
  Shikaku.Pattern.compile_named Shikaku.Pattern.compile_core \
  Shikaku.Bytes.decode_encode_of_valid Shikaku.Bytes.validate_encoded \
  Shikaku.Bytes.Validated.run_of_evaluate Shikaku.Bytes.emitPlan_correct \
  Shikaku.Bytes.lower_correct Shikaku.Surface.eval_views \
  Shikaku.Bytes.assemble_correct Shikaku.Pattern.check_length \
  Shikaku.Pattern.recognize_keys Shikaku.Pattern.recognize_lengths \
  Shikaku.Pattern.assemble_correct \
  Shikaku.compileProgram_named_bytes Shikaku.compileProgram_core_bytes \
  Shikaku.requirements_iff Shikaku.executeFinite_eq Shikaku.preparation_iff \
  Shikaku.Surface.conjoin_iff Shikaku.Surface.Interface.run_eq \
  Shikaku.Wasm.within_eq Shikaku.Wasm.sumCmp_eq \
  Shikaku.Wasm.bits_eq Shikaku.Op.roundtrip Shikaku.decoded_size \
  Shikaku.Surface.TypeExpr.subst_comp Shikaku.Surface.TypeExpr.substWeight_eq \
  Shikaku.Surface.TypeExpr.substDepth_eq Shikaku.Surface.Record.project_subst \
  Shikaku.Surface.infer_sound Shikaku.Surface.infer_determined \
  Shikaku.Lease.assembled Shikaku.Lease.checked \
  Shikaku.Surface.checkCoverage_iff Shikaku.Surface.select_correct \
  Shikaku.Surface.select_padding Shikaku.Surface.guardPolicy_rejects \
  Shikaku.CaveatExample.checked Shikaku.CaveatExample.assembled \
  Shikaku.Grant.shortest_spec Shikaku.validation_iff Shikaku.Grant.decision_iff Shikaku.Status.decision_iff \
  Shikaku.specialize_correct Shikaku.Status.specialized Shikaku.Status.specialized_iff \
  Shikaku.Status.refines Shikaku.Status.noninterference \
  Shikaku.Status.history_noninterference > .lake/proofs.ndjson
nanoda_bin tools/nanoda.json
```

Check that Nanoda reports a nonempty set of declarations and no errors.
It does not establish that the exported statement matches the requirement
you had in mind. Both paths depend on what definitions were elaborated
and exported. For a stronger review, state the expected proposition
independently in a trusted environment and compare declarations. See
Lean's [proof validation guide](https://lean-lang.org/doc/reference/4.37.0/ValidatingProofs/)
for the distinction between replay, external checking, and comparison.

## Check the generated Rust

For [direct Rust output](THREE-WAYS.md#generate-a-named-rust-predicate),
CI regenerates the [quota](../rust/tests/fixtures/quota_aot.rs),
[narrow quota](../rust/tests/fixtures/narrow_aot.rs),
[upload](../rust/tests/fixtures/upload_aot.rs), and
[status](../rust/tests/fixtures/status_aot.rs) modules. It compares the
files byte for byte and tests the resulting decisions in Rust. A fresh
file can still contain a printer bug. The specialization theorem ends
at the typed expression, before rendering field accesses, operators,
and parentheses.

From `lean/` after the build, check the bytes against the Lean literals
before comparing the emitted Rust with the fixture:

```sh
lake env lean --run Main.lean compile ../examples/grant.shk ../grant.shkc
lake env lean --run Main.lean compile ../examples/status.shk ../status.shkc
lake env lean --run Main.lean compile ../examples/quota.shk ../quota.shkc
lake env lean --run Check.lean --binaries ../grant.shkc ../status.shkc
lake env lean --run Main.lean specialize ../status.shkc .lake/status.rs
cmp .lake/status.rs ../rust/tests/fixtures/status.rs
lake env lean --run Main.lean specialize ../quota.shkc .lake/quota.rs
cmp .lake/quota.rs ../rust/tests/fixtures/quota.rs
lake env lean --run Main.lean bindings ../examples/status.shk .lake/status_bindings.rs
cmp .lake/status_bindings.rs ../rust/tests/fixtures/status_bindings.rs
```

CI reproduces the generated files and runs the [typed bindings](../rust/tests/status_bindings.rs)
on the 17 cases derived from `ShellGuard.allowed`. Distinct values at
each position also catch swaps that preserve a comparison. CI checks
that [assigning ticks to the Unix clock](../rust/tests/ui/status_clocks.rs)
fails for the expected reason.

The typed adapter has its own exhaustive check. Run it from `rust/`
with Kani 0.69.0 and optimized MIR.

```sh
RUSTFLAGS="-Zmir-opt-level=3" cargo kani --tests --harness status_packing_preserves_tables --output-format terse
```

The [harness](../rust/tests/status_bindings.rs) maps symbolic tables to
named fields in the independent fixture order. It checks that packing
returns the original tables and that both the named `Inputs::status`
and the adapter's `Inputs::allowed` agree with the raw array function.
This checks a specific field assignment. It cannot check how a host
samples a clock.

For the separate comparison of the raw array function with the VM,
run the following from `rust/` with Kani 0.68.0:

```sh
cargo kani --tests --harness fixed_status_matches_specialization --output-format terse
```

The [harness](../rust/tests/status.rs) fixes the 72 bytes from
`../status.shkc` and leaves every bit of the three input arrays symbolic.
It checks that the interpreter returns `Ok(generated::allowed(...))`
with budget 34. Look for successful verification and all three covers:
allow, deny, and an allowed grant whose endpoint exceeds `u64::MAX`.
The unwind bound includes the loop exit after instruction 34.

If CBMC runs out of memory, a failed run leaves the question open.
With Kani 0.68.0 you can also try optimizing Rust's intermediate
representation (MIR) before model checking. Run this from `rust/`.

```sh
RUSTFLAGS="-Zmir-opt-level=3" cargo kani --tests --harness fixed_status_matches_specialization --output-format terse
```

This option uses the nightly compiler that comes with Kani. Record
the flag with the result because the checker sees optimized MIR. The
program, symbolic inputs, assertions, covers, and unwind bound stay
the same. Check all three covers again.

This compares two Rust implementations for one program. It cannot
exclude a shared mistake, prove the printer for other programs, or
verify the host's mapping of real requests to slots. Review that mapping
against [the entry block](../examples/status.shk) and `Status.facts`.

For the quota, [run the Aeneas proofs](../tests/aeneas/README.md).
Charon reads the same `quota.rs` and `quota_aot.rs` that CI compares
with the printers' output. Aeneas translates them to Lean. For every
triple of words, [`QuotaProof`](../tests/aeneas/QuotaProof.lean) proves
that both translations return normally and agree with `executeFinite` on
the twelve literal bytes at budget four. This check trusts the Rust
translation and its library models. It does not cover the Rust VM.

[OptimizerProof](../tests/aeneas/OptimizerProof.lean) applies the same
check to the named Rust predicates for the [cost policy](../superoptimize/policy.shk)
and [decoded shifts](../superoptimize/pi32v2/asr.shk). Here the Rust
side uses records directly while the VM takes tables. The two
independent input layouts make a wrong field access observable in
the proof whenever it changes the answer.

The [Rust finalizer proof](../tests/aeneas/VmProof.lean) checks
`finish` and its calls to `Stack::flag` and `Stack::pop` on all Rust
stacks. It proves agreement with `executeFinite` given corresponding
final stacks and successful Lean execution. The [extraction inventory](../tests/aeneas/AUDIT.md)
lists the library operations and the remaining gaps. Proving that
the Rust dispatch loop produces that stack is a separate obligation.

The [namespace harness](../rust/tests/generated_namespace.rs) checks
the named and table-based quota predicates in a host that aliases
itself as `core`. Both must agree with an independent widened sum for
all inputs. Check the two covers, including overflow at a zero limit.
Run from `rust/` with Kani 0.69.0.

```sh
RUSTFLAGS="-Zmir-opt-level=3" cargo kani --tests --harness host_alias_preserves_quota --output-format terse
```

The [quota harness](../rust/tests/quota.rs) compares each Rust path
with a separate `u128` sum. CI checks the file against the same 12
literal bytes and runs concrete tests. From `rust/`, check all 192
input bits symbolically with optimized MIR:

```sh
SHIKAKU_QUOTA_FILE=../quota.shkc cargo test --locked --test quota
RUSTFLAGS="-Zmir-opt-level=3" cargo kani --tests --harness fixed_quota_matches_sum --output-format terse
```

Expect both covers: an allowed request and a denied sum above
`u64::MAX`. The unwind bound of five includes the loop exit after
four instructions. Kani checks three fixed programs (equality, strict
order, and inclusive order) for all triples of words. It also checks the
generated Rust for the inclusive quota. This does not prove the parser,
arbitrary programs, or the Wasm encoder.

## Check one Rust instruction

Can a malformed instruction panic the interpreter? For example,
`within` needs three words. With only two, it should return an error
even if both are `u64::MAX`. A literal at depth 32 must also fail
without writing past the stack. Both cases are possible in the
[Kani harnesses](../rust/src/proofs.rs). These call the same
[`step`](../rust/src/lib.rs#L447) as scalar validation and evaluation.

From `rust/`, use Kani 0.69.0 on x86-64 with optimized MIR.

```sh
RUSTFLAGS="-Zmir-opt-level=3" cargo kani --output-format terse --solver minisat
```

Expect 33 depth checks, `step_00` through `step_32`, plus `wide_literal`
and `final_result`, along with the [three byte checks](#check-the-byte-input-model)
and the [nine-byte extraction check](#check-binary-patterns).
To run just the scalar checks in smaller groups, repeat the command
with each of `--harness step_0`, `--harness step_1`, `--harness step_2`,
`--harness step_3`, `--harness wide_literal`, and `--harness final_result`.
Check for no failures and both covers at each depth: a successful
step and a missing input. The `wide_literal` covers exercise a short
payload, a full payload, and one followed by another instruction.
`final_result` must reach allow, deny, and error. These witnesses
help detect an overconstrained model. They are separate from the
universal checks for panics and the stack bound.

The `wide_literal` harness starts with an empty stack and the pair
`14, 0`. It checks every `u64` encoded little-endian: fewer than eight
payload bytes must fail as truncated, and a complete word below 256
must fail as noncanonical. Otherwise the step must push exactly that
word and return the remaining bytes unchanged. The harness uses
zero, one, or two trailing bytes after a complete payload. Four loop
unwindings cover three slots in the stack setup and the loop exit.

Review the following argument when changing the VM:

1. [`run_with`](../rust/src/lib.rs#L411) starts at depth zero. The stack invariant
   is just `len <= MAX_STACK_DEPTH`. No well-typed prefix is assumed.
2. At each possible depth, Kani varies the opcode, operand, and up to
   ten arbitrary following bytes. Only opcode 14 can read past the pair,
   and it reads at most eight bytes. The top three live values can
   have any of the four tags and arbitrary payloads. The loop sends
   opcodes 16 through 18 to a separate handler. The scalar handler
   rejects those opcodes, and [the byte handler](../rust/src/bytes.rs)
   uses at most two slots. This suffices because the [opcode
   table](GRAMMAR.md) has no operation that reads below those values.
   Once exposed, a deeper value is arbitrary in the next step's model.
3. Validation starts with arbitrary requirement counters. Evaluation
   varies all three table lengths from 0 through 256 and the contents at
   the addressed slot. A load reads only that slot. No byte operand can
   observe a longer table or distinguish it from its first 256 entries.
4. A step must return without panicking and preserve the depth bound,
   even on error. An error ends the run. On success the loop consumes
   two bytes for the pair plus eight for a wide literal. The remaining
   slice is strictly shorter and still even in length. The loop counts
   each instruction once and checks the limit before incrementing.
   [`finish`](../rust/src/lib.rs#L568) checks the final result for an
   arbitrary bounded depth, including an empty stack and a lone ID.

Kani checks the transition and final result. The argument that these
cases cover the loop is by inspection. In particular, review the
header, length, and budget checks in `Program` separately. This is
neither a machine-checked proof of the whole crate nor a proof that
the decision is correct. It excludes the C wrapper, foreign pointer
contracts, formatting, host resource exhaustion, and future extensions.
An extension that reads more operands or calls external code needs
its own argument before relying on this one.

## Make the proof fail

In a disposable copy, change only the certificate test in the typed
`policy` in `Shikaku/Status.lean`:

```diff
-      (.and (.and (.le (.word 3) (.word 4)) (.lt (.word 4) (.word 5)))
+      (.and (.and (.le (.word 3) (.word 4)) (.le (.word 4) (.word 5)))
```

Run `lake build` again. The `policy_iff` proof is left with an obligation
equivalent to `unix <= validUntil ↔ unix < validUntil` under the other
conditions. The `cert-end` vector sets both to 500 and satisfies those
conditions. The changed policy grants access, while the reference denies.
The pinned-byte theorem also fails. Restore the original before rebuilding.

Can the VM compute the right value while the instructions differ? In
[`Compiler.lean`](../lean/Shikaku/Compiler.lean), reverse the
operands in just the premises of the `and` rule. Add commutativity to
the simplifier in `Emits.sound` to justify the reversed Boolean result.

```diff
-      Emits b (.and :: k) m → Emits a m out → Emits (.and a b) k out
+      Emits a (.and :: k) m → Emits b m out → Emits (.and a b) k out
```

```diff
-    simp [*, Expr.eval, pack, run, step, window]
+    simp [*, Expr.eval, pack, run, step, window, Bool.and_comm]
```

Run `lake build Shikaku.Compiler`. The stack and uniqueness proofs
still pass. Now run `lake build Shikaku.ScalarReference`. The
[comparison with the old emitter](../lean/Shikaku/ScalarReference.lean)
fails in the `and` case of `Emits.agrees`. For example, the new rule
reads flag 1 before flag 0 for `.and (.flag 0) (.flag 1)`.

What if the rules permit **both** orders? Restore the original `and`
rule, keep `Bool.and_comm`, and add a second rule just below `and`.

```lean
  | swapped {a b : Expr .flag} {k m out : List Op} :
      Emits a (.and :: k) m → Emits b m out → Emits (.and a b) k out
```

Run `lake build Shikaku.Compiler` again. Lean warns that two
constructors match. The builder can still choose the original order,
but `Emits.unique` fails because the same expression now admits two
different lists. Remove `swapped` and `Bool.and_comm`, then rebuild.

Can the evaluator fetch both inputs and still reverse the comparison?
Try changing [`Graph.compute`](../lean/Shikaku/Scheduling.lean)
to pass `args` to `step` in place of `args.reverse`. Run
`lake build Shikaku.Scheduling`. The proof of `suffix` fails when it
tries to use `one_step`. The operands arrive in source order, but the
stack expects the last operand on top. Comparing 12 with 20 would
now ask whether 20 is less than 12. Restore the reversal and rebuild.
The [eight-node experiment](EXTENSIONS.md#can-a-scheduler-change-the-answer)
also checks the effect of an extra load on finite inputs.

Can a byte program pass validation and still compute the wrong answer?
In [the byte compiler](../lean/Shikaku/ByteCompile.lean), make every
sum comparison strict.

```diff
-  | .sum op a b c, k => word a (word b (word c (.scalar (.sumCmp op) :: k)))
+  | .sum _ a b c, k => word a (word b (word c (.scalar (.sumCmp .lt) :: k)))
```

The stack effect and instruction count stay the same. For a 12-byte
upload, offset 10 and count 2 should fit exactly. The changed program
asks whether `10 + 2 < 12` and denies. Run `lake build Shikaku.ByteLower`.
The sum case of `emitPlan_correct` fails because the emitted comparison
no longer follows the operator in the plan. Restore the original rule.

For a different failure, change only `lt` to `le` in
`../examples/status.core.shk`, or swap the `request.valid_from` and
`request.valid_until` slots in the `entry` block of `../examples/status.shk`.
The library still builds, but `lake env lean --run Check.lean` must fail:
the compiler no longer emits the proved bytes. This is why CI checks
both the proof and the file actually sent to Rust.

## Follow the information-flow claim

Inspect `Status.history_noninterference` and the definitions of
`publicQueries`, `summary`, and `encode`. Private plans can differ in
contents and update count. Public exchanges and the staging deadline must
agree. This is a two-run statement about packet bytes. A model that
declared the entire private command public could prove a useless version
of noninterference. Deciding what counts as public is a review task.
