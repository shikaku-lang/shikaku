import Lean
import Shikaku

/-!
# What did Lean prove, and what did it assume?

Begin with `Shikaku.Status.decision_iff` in the output. `#check` prints
the type of the proof, which is the proposition it establishes. Compare
the two sides of its `↔` in [Status.lean](Shikaku/Status.lean) with the
[reference policy](Shikaku/Reference.lean). In particular, decide whether
the modeled inputs and the meaning of an allowed request match your intent.

`#print axioms` answers a different question. Which assumptions did this
proof use, including those inherited from helpers? The final command
checks those dependencies for every declaration imported from the
[project library](Shikaku.lean), including private definitions.

See the [audit guide](../docs/AUDIT.md#reproduce-the-checks) for how to
run this file and replay proofs. [Checking actual compiler output](Check.lean)
and [testing Rust](../rust/tests/status.rs) are separate tasks.
-/

-- Start with arithmetic, compilation, and execution. Pay attention to
-- which statements require successful compilation and which quantify
-- over arbitrary bytes, including programs the compiler never emits.
#check Shikaku.validAt64_eq
#check Shikaku.Quota.fits_iff
#check Shikaku.Quota.fits64_iff
#check Shikaku.Quota.lower_eq
#check Shikaku.Quota.assembled
#check Shikaku.Quota.decision
#check Shikaku.Quota.finite_decision
#check Shikaku.Quota.window_eq_sum
#check Shikaku.Widths.guard_iff
#check Shikaku.Widths.guard_value
#check Shikaku.Widths.protect_iff
#check Shikaku.Widths.protect_length
#check Shikaku.Widths.protect_stack
#check Shikaku.Widths.erase_correct
#check Shikaku.Widths.entry_iff
#check Shikaku.Widths.quota_decision
#check Shikaku.Bytes.admit_erasure
#check Shikaku.Bytes.View.length_le
#check Shikaku.Bytes.View.len_eq
#check Shikaku.Bytes.fits_iff
#check Shikaku.Bytes.equal_iff
#check Shikaku.Bytes.measured_le
#check Shikaku.Bytes.totalCharge_eq
#check Shikaku.Bytes.totalCharge_none_iff
#check Shikaku.Bytes.preparePair_iff
#check Shikaku.Bytes.fingerprint_decision
#check Shikaku.Bytes.oversized
#check Shikaku.Bytes.rows_roundtrip
#check Shikaku.Bytes.runLeaves_shape
#check Shikaku.Bytes.Validated.terminates
#check Shikaku.Bytes.Validated.admission_iff
#check Shikaku.Bytes.assemble_valid
#check Shikaku.Bytes.Validated.accounting
#check BinaryPatterns.cut_eq_some_iff
#check BinaryPatterns.cut_length
#check BinaryPatterns.sound
#check BinaryPatterns.complete
#check BinaryPatterns.unique
#check BinaryPatterns.unique_input
#check Shikaku.Pattern.span_iff
#check Shikaku.Pattern.window_bounds
#check Shikaku.Pattern.extract_spec
#check Shikaku.Pattern.substitute_eval
#check Shikaku.Pattern.roundtrip
#check Shikaku.Pattern.assemble_valid
#check Shikaku.Pattern.assemble_recognition
#check Shikaku.Pattern.Validated.admission_iff
#check Shikaku.Pattern.Validated.terminates
#check Shikaku.Pattern.overlay_lookup
#check Shikaku.Pattern.Validated.accounting
#check Shikaku.Pattern.check_counts
#check Shikaku.Pattern.assemble_outcome
#check Shikaku.Pattern.assemble_mismatch_iff
#check Shikaku.Pattern.Captures.total
#check Shikaku.Pattern.assemble_decision
#check Shikaku.Pattern.recognize_eq
#check Shikaku.Pattern.compiled_patterns
#check Shikaku.Pattern.compile_named
#check Shikaku.Pattern.compile_core
#check Shikaku.Bytes.decode_encode_of_valid
#check Shikaku.Bytes.validate_encoded
#check Shikaku.Bytes.Validated.run_of_evaluate
#check Shikaku.Bytes.emitPlan_correct
#check Shikaku.Bytes.lower_correct
#check Shikaku.Surface.eval_views
#check Shikaku.Bytes.assemble_correct
#check Shikaku.Pattern.check_length
#check Shikaku.Pattern.recognize_keys
#check Shikaku.Pattern.recognize_lengths
#check Shikaku.Pattern.assemble_correct
#check Shikaku.compileProgram_named_bytes
#check Shikaku.compileProgram_core_bytes
#check Shikaku.compileProgram_scalar
#check Shikaku.Op.roundtrip
#check Shikaku.decoded_size
#check Shikaku.bytecode_correct
#check Shikaku.compileSource_correct
#check Shikaku.ScalarWitness.build
#check Shikaku.ScalarWitness.Emits.sound
#check Shikaku.ScalarWitness.Emits.unique
#check Shikaku.ScalarWitness.build_eq
#check Shikaku.ScalarWitness.emits_iff
#check Shikaku.ScalarWitness.assemble_eq
#check Shikaku.ScalarWitness.source_eq
#check Shikaku.ScalarWitness.driver_agrees
#check Shikaku.Surface.conjoin_iff
#check Shikaku.Surface.Interface.run_eq
#check Shikaku.Surface.TypeExpr.subst_comp
#check Shikaku.Surface.TypeExpr.substWeight_eq
#check Shikaku.Surface.TypeExpr.substDepth_eq
#check Shikaku.Surface.Record.project_subst
#check Shikaku.Surface.infer_sound
#check Shikaku.Surface.infer_determined
#check Shikaku.Lease.assembled
#check Shikaku.Lease.checked
#check Shikaku.Surface.checkCoverage_iff
#check Shikaku.Surface.select_correct
#check Shikaku.Surface.select_padding
#check Shikaku.Surface.guardPolicy_rejects
#check Shikaku.CaveatExample.checked
#check Shikaku.CaveatExample.assembled
#check Shikaku.validation_iff
#check Shikaku.requirements_iff
#check Shikaku.executeFinite_eq
#check Shikaku.preparation_iff
#check Shikaku.Scheduling.schedule_correct
#check Shikaku.Scheduling.schedule_finite
#check Shikaku.specialize_correct
#check Shikaku.Wasm.within_eq
#check Shikaku.Wasm.sumCmp_eq
#check Shikaku.Wasm.bits_eq

-- Apply the general results to particular programs. The last statements
-- move from a single decision to the packets visible over many requests.
#check Shikaku.Status.specialized
#check Shikaku.Status.specialized_iff
#check Shikaku.Grant.decision_iff
#check Shikaku.Grant.shortest_spec
#check Shikaku.Status.decision_iff
#check Shikaku.Status.refines
#check Shikaku.Status.noninterference
#check Shikaku.Status.history_noninterference

-- Display the transitive axiom dependencies of the same selection, so a
-- reviewer can inspect each theorem even when the full audit passes.
#print axioms Shikaku.validAt64_eq
#print axioms Shikaku.Quota.fits_iff
#print axioms Shikaku.Quota.fits64_iff
#print axioms Shikaku.Quota.lower_eq
#print axioms Shikaku.Quota.assembled
#print axioms Shikaku.Quota.decision
#print axioms Shikaku.Quota.finite_decision
#print axioms Shikaku.Quota.window_eq_sum
#print axioms Shikaku.Widths.guard_iff
#print axioms Shikaku.Widths.guard_value
#print axioms Shikaku.Widths.protect_iff
#print axioms Shikaku.Widths.protect_length
#print axioms Shikaku.Widths.protect_stack
#print axioms Shikaku.Widths.erase_correct
#print axioms Shikaku.Widths.entry_iff
#print axioms Shikaku.Widths.quota_decision
#print axioms Shikaku.Bytes.admit_erasure
#print axioms Shikaku.Bytes.View.length_le
#print axioms Shikaku.Bytes.View.len_eq
#print axioms Shikaku.Bytes.fits_iff
#print axioms Shikaku.Bytes.equal_iff
#print axioms Shikaku.Bytes.measured_le
#print axioms Shikaku.Bytes.totalCharge_eq
#print axioms Shikaku.Bytes.totalCharge_none_iff
#print axioms Shikaku.Bytes.preparePair_iff
#print axioms Shikaku.Bytes.fingerprint_decision
#print axioms Shikaku.Bytes.oversized
#print axioms Shikaku.Bytes.rows_roundtrip
#print axioms Shikaku.Bytes.runLeaves_shape
#print axioms Shikaku.Bytes.Validated.terminates
#print axioms Shikaku.Bytes.Validated.admission_iff
#print axioms Shikaku.Bytes.assemble_valid
#print axioms Shikaku.Bytes.Validated.accounting
#print axioms BinaryPatterns.cut_eq_some_iff
#print axioms BinaryPatterns.cut_length
#print axioms BinaryPatterns.sound
#print axioms BinaryPatterns.complete
#print axioms BinaryPatterns.unique
#print axioms BinaryPatterns.unique_input
#print axioms Shikaku.Pattern.span_iff
#print axioms Shikaku.Pattern.window_bounds
#print axioms Shikaku.Pattern.extract_spec
#print axioms Shikaku.Pattern.substitute_eval
#print axioms Shikaku.Pattern.roundtrip
#print axioms Shikaku.Pattern.assemble_valid
#print axioms Shikaku.Pattern.assemble_recognition
#print axioms Shikaku.Pattern.Validated.admission_iff
#print axioms Shikaku.Pattern.Validated.terminates
#print axioms Shikaku.Pattern.overlay_lookup
#print axioms Shikaku.Pattern.Validated.accounting
#print axioms Shikaku.Pattern.check_counts
#print axioms Shikaku.Pattern.assemble_outcome
#print axioms Shikaku.Pattern.assemble_mismatch_iff
#print axioms Shikaku.Pattern.Captures.total
#print axioms Shikaku.Pattern.assemble_decision
#print axioms Shikaku.Pattern.recognize_eq
#print axioms Shikaku.Pattern.compiled_patterns
#print axioms Shikaku.Pattern.compile_named
#print axioms Shikaku.Pattern.compile_core
#print axioms Shikaku.Bytes.decode_encode_of_valid
#print axioms Shikaku.Bytes.validate_encoded
#print axioms Shikaku.Bytes.Validated.run_of_evaluate
#print axioms Shikaku.Bytes.emitPlan_correct
#print axioms Shikaku.Bytes.lower_correct
#print axioms Shikaku.Surface.eval_views
#print axioms Shikaku.Bytes.assemble_correct
#print axioms Shikaku.Pattern.check_length
#print axioms Shikaku.Pattern.recognize_keys
#print axioms Shikaku.Pattern.recognize_lengths
#print axioms Shikaku.Pattern.assemble_correct
#print axioms Shikaku.compileProgram_named_bytes
#print axioms Shikaku.compileProgram_core_bytes
#print axioms Shikaku.compileProgram_scalar
#print axioms Shikaku.Op.roundtrip
#print axioms Shikaku.decoded_size
#print axioms Shikaku.bytecode_correct
#print axioms Shikaku.compileSource_correct
#print axioms Shikaku.ScalarWitness.build
#print axioms Shikaku.ScalarWitness.Emits.sound
#print axioms Shikaku.ScalarWitness.Emits.unique
#print axioms Shikaku.ScalarWitness.build_eq
#print axioms Shikaku.ScalarWitness.emits_iff
#print axioms Shikaku.ScalarWitness.assemble_eq
#print axioms Shikaku.ScalarWitness.source_eq
#print axioms Shikaku.ScalarWitness.driver_agrees
#print axioms Shikaku.Surface.conjoin_iff
#print axioms Shikaku.Surface.Interface.run_eq
#print axioms Shikaku.Surface.TypeExpr.subst_comp
#print axioms Shikaku.Surface.TypeExpr.substWeight_eq
#print axioms Shikaku.Surface.TypeExpr.substDepth_eq
#print axioms Shikaku.Surface.Record.project_subst
#print axioms Shikaku.Surface.infer_sound
#print axioms Shikaku.Surface.infer_determined
#print axioms Shikaku.Lease.assembled
#print axioms Shikaku.Lease.checked
#print axioms Shikaku.Surface.checkCoverage_iff
#print axioms Shikaku.Surface.select_correct
#print axioms Shikaku.Surface.select_padding
#print axioms Shikaku.Surface.guardPolicy_rejects
#print axioms Shikaku.CaveatExample.checked
#print axioms Shikaku.CaveatExample.assembled
#print axioms Shikaku.validation_iff
#print axioms Shikaku.requirements_iff
#print axioms Shikaku.executeFinite_eq
#print axioms Shikaku.preparation_iff
#print axioms Shikaku.Scheduling.schedule_correct
#print axioms Shikaku.Scheduling.schedule_finite
#print axioms Shikaku.specialize_correct
#print axioms Shikaku.Wasm.within_eq
#print axioms Shikaku.Wasm.sumCmp_eq
#print axioms Shikaku.Wasm.bits_eq
#print axioms Shikaku.Status.specialized
#print axioms Shikaku.Status.specialized_iff
#print axioms Shikaku.Grant.decision_iff
#print axioms Shikaku.Grant.shortest_spec
#print axioms Shikaku.Status.decision_iff
#print axioms Shikaku.Status.refines
#print axioms Shikaku.Status.noninterference
#print axioms Shikaku.Status.history_noninterference

open Lean

-- `run_cmd` runs while Lean processes this file. Keeping the command
-- outside the library lets it inspect the finished imported modules.
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0

  -- The two arrays advance together. Select modules by their hierarchical
  -- name, so `Shikaku.Wire` counts but an unrelated library does not.
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Shikaku).isPrefixOf mod then
      for decl in data.constNames do
        -- Follow dependencies even across module boundaries. Accept
        -- only propositional extensionality, classical choice, and the
        -- rule identifying related representatives in a quotient.
        for ax in ← collectAxioms decl do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl} depends on disallowed axiom {ax}"
        count := count + 1

  -- An empty selection would pass every check above, even if a change
  -- to the imports accidentally excluded the whole project.
  if count == 0 then throwError "no project declarations found"
  logInfo m!"Audited {count} declarations"
