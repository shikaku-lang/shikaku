import Dependency
import Policy
import riscv.Subtract

/-!
# Which inputs does the RV32IMAC subtraction branch reveal?

The blend skips a correction for MIN minus zero. Changing just the
subtrahend to one makes the branch fall through. Changing just the
minuend to zero restores the skip. Both operands can therefore
change the path even when we hold the other fixed.

Observe the direction of each conditional branch. The straight-line
executor accepts only arithmetic and a final return. The blend adds
one BGE between such blocks. This model excludes the return address,
instruction latency, and the surrounding program.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Saturation (Word)

/-- A caller chooses once for each operand whether to disclose it.
All other incoming register values can vary independently. -/
def publicOperands (left right : Bool) (r : Regs 32) : Word × Word :=
  (if left then r 10 else 0, if right then r 11 else 0)

/-- Successful execution of the XOR body has no conditional branches.
For the blend, record the decision that actually selected the path.
Decode failure must remain distinct from a successful empty trace. -/
def subtractTrace (blend : Bool) (r : Regs 32) : Option (List Bool) :=
  if blend then
    (rv32imacSubtractSizeExec rv32imacSubtractSizeCode r).map fun output => [output.1]
  else
    (run true rv32imacSubtractCode r).map fun _ => []

private def args (x y : Word) : Regs 32 :=
  fun i => if i = 10 then x else if i = 11 then y else 0

/-- The counterexamples need only three register files. The positive
direction must account for every possible incoming register file. -/
theorem blend_trace_iff (left right : Bool) :
    Determines (publicOperands left right) (subtractTrace true) ↔ (left && right) = true := by
  have trace (r : Regs 32) :
      subtractTrace true r = some [!((r 10).ssubOverflow (r 11))] := by
    rw [subtractTrace, rv32imac_subtract_size_exec]
    rfl
  constructor
  · intro dep
    -- MIN - 1 overflows. Replacing either input with zero changes
    -- the decision, so both changes must be visible to the caller.
    let low := BitVec.intMin 32
    have changeLeft := dep (args low 1) (args 0 1)
    have changeRight := dep (args low 1) (args low 0)
    rw [trace, trace] at changeLeft changeRight
    apply Bool.and_eq_true_iff.mpr
    constructor
    · cases left
      · exact absurd (changeLeft rfl) (by decide)
      · rfl
    · cases right
      · exact absurd (changeRight rfl) (by decide)
      · rfl
  · intro both a b same
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp both
    have eq : (a 10, a 11) = (b 10, b 11) := same
    rw [trace, trace, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2]

/-- The Rust adapter marks both traces as known. Only the blend is
input-dependent. Leave the measurements arbitrary so the argument
does not rely on either implementation winning. -/
def subtractCost (blend : Bool) (bytes instructions : UInt64) : Policy.Cost :=
  ⟨bytes, instructions, true, blend⟩

/-- For these two bodies the constant-time filter admits exactly the
cases where the public operands determine all branch directions. -/
theorem rv32imac_subtract_disclosure (blend speed left right : Bool) (bytes instructions : UInt64) :
    Policy.permitted ⟨speed, true, left && right⟩ (subtractCost blend bytes instructions) = true ↔
      Determines (publicOperands left right) (subtractTrace blend) := by
  cases blend
  · -- Each successful straight-line execution returns the same empty
    -- trace, even when its arithmetic result depends on both secrets.
    have fixed (r : Regs 32) : subtractTrace false r = some [] := by
      rw [subtractTrace, rv32imac_subtract_correct]
      rfl
    exact ⟨fun _ a b _ => (fixed a).trans (fixed b).symm, fun _ => rfl⟩
  · exact (blend_trace_iff left right).symm

/-- Connect the VM's decision to the actual branch observations.
A permitted trace can be reconstructed from the public view alone,
and the requested cost must still fit the inclusive bound. -/
theorem rv32imac_subtract_decision (blend speed left right : Bool) (bytes instructions limit : UInt64) :
    let request : Policy.Request := ⟨speed, true, left && right⟩
    let cost := subtractCost blend bytes instructions
    Policy.run request cost limit = some true ↔
      (∃ h : Word × Word → Option (List Bool),
        ∀ r, h (publicOperands left right r) = subtractTrace blend r) ∧
      (Policy.score request cost).toNat ≤ limit.toNat := by
  dsimp only
  rw [Policy.decision, Option.some.injEq, Bool.and_eq_true_iff, decide_eq_true_eq,
    rv32imac_subtract_disclosure, determines_iff]

/-- info: 'Superoptimize.RiscV.rv32imac_subtract_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rv32imac_subtract_decision

end Superoptimize.RiscV
