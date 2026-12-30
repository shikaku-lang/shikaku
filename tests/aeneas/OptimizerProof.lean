import CostPolicy
import ShiftCheck
import Policy
import ShiftRule

/-!
# Do the generated predicates agree with the finite Shikaku VM?

Charon reads the same two modules that Cargo compiles. Aeneas translates
their record declarations, field accesses, arithmetic, and short-circuit
branches. Neither theorem assumes that the Rust printer chose the right
fields. Each relates the named input records to the VM's independent
slot assignment and requires a normal return with the same answer.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Superoptimize

namespace OptimizerProof

/-- Preserve all 64 bits when supplying a VM word to the Rust model. -/
def word (x : UInt64) : U64 := ⟨x.toBitVec⟩

@[simp] theorem word_val (x : UInt64) : (word x).val = x.toNat := by rfl

/-- The search tightens the limit after each success. Allow any limit,
including zero, regardless of how the caller obtained it. -/
def inputs (r : Policy.Request) (c : Policy.Cost) (limit : UInt64) : cost_policy.Inputs :=
  { c := { bytes := word c.bytes, instructions := word c.instructions,
           known := c.known, observes_input := c.observesInput }
    r := { speed := r.speed, constant_time := r.constantTime,
           public_input := r.publicInput, limit := word limit } }

/-- The VM spends 25 steps even when the cost is already too high.
Rust can return early. Both must decide the same inclusive bound and
the same disclosure policy for every combination of the five flags. -/
theorem fits (r : Policy.Request) (c : Policy.Cost) (limit : UInt64) :
    cost_policy.Inputs.fits (inputs r c limit) ⦃ b => Policy.run r c limit = some b ⦄ := by
  -- Decide which cost matters before opening the translated branches.
  -- This leaves one symbolic comparison and the trace conditions.
  cases hs : r.speed <;> cases ht : r.constantTime <;>
    simp [cost_policy.Inputs.fits, inputs, Policy.decision, Policy.permitted,
      Policy.score, hs, ht]
  all_goals split_ifs <;> simp_all

/-- Keep all three fields unrestricted. A valid decoded instruction
satisfies additional register and count bounds, but the Rust method
accepts ordinary u64 values in every position. -/
def shift (src dst count : UInt64) : shift_check.Shift :=
  { src := word src, dst := word dst, count := word count }

/-- The VM evaluates the two additions in Nat. The generated method
shares one u128 addition. Check even the case where the two counts
sum to more than the largest u64. -/
theorem replaces (aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount : UInt64) :
    shift_check.Inputs.replaces
      { a := shift aSrc aDst aCount, b := shift bSrc bDst bCount, c := shift cSrc cDst cCount }
      ⦃ result => ShiftRule.run aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount =
        some result ⦄ := by
  -- The casts preserve the two addends. The step rule for checked
  -- addition requires their sum to fit, which follows from
  -- 2 * (2^64 - 1) < 2^128. Carry that exact sum into every branch.
  simp [shift_check.Inputs.replaces, shift, lift, ShiftRule.decision]
  step
  simp_all [UScalar.eq_equiv]
  split_ifs <;> simp_all

/-- info: 'OptimizerProof.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OptimizerProof.fits

/-- info: 'OptimizerProof.replaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OptimizerProof.replaces

end OptimizerProof
