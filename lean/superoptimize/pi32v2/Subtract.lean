import pi32v2.Arithmetic
import Subtract

/-!
# Can the subtraction probe avoid a conditional move?

The [probe](../../../superoptimize/pi32v2/subtract.shk) keeps the
wrapped difference in r2. The [synthesized window](Window.lean)
reuses r1 for the operand comparison before the correction overwrites
it. As in [Arithmetic](Arithmetic.lean), observe r0 at RTS.

The [20-byte alternative](../../../superoptimize/pi32v2/subtract_size.shk)
executes a move only if the difference fits. Observe the decision as
well as r0. A correct return value alone cannot justify a fixed trace.
-/

set_option autoImplicit false

namespace Superoptimize.Schedule
open Saturation (Word clamp)

/-- The two XORs and the AND use six bytes. The first XOR must
read x in r0 before the second XOR replaces it with x XOR z. -/
def subtractCode : List UInt8 :=
  [0x0a, 0x1e, 0x09, 0x19, 0x28, 0x19, 0x90, 0x19, 0xa9, 0xbf, 0x29, 0x19,
   0x39, 0x3f, 0x88, 0xbf, 0x90, 0x19, 0x28, 0x19, 0x80, 0x00]

/-- Encoding the recovered witness, including the fixed prefix and
suffix, reproduces every byte given to the ISA decoder below. -/
theorem subtractCode_eq_window : subtractCode = Replay.image true := by rfl

/-- Decoding the measured bytes returns the clamped difference for
every input, independently of the incoming scratch registers. -/
theorem subtract_correct (r : Pi32v2.Reg → Word) :
    result subtractCode r = some (clamp ((r 0).toInt - (r 1).toInt)) := by
  -- The decoder and the synthesized register updates reduce to the
  -- same word expression. Reaching RTS wraps the proved result in some.
  exact congrArg some (Window.difference (r 0) (r 1))

def subtractProbe : Probe where
  name := "pi32v2/subtract"
  code := subtractCode
  Regs := Pi32v2.Reg → Word
  result := result
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_correct

/-- The public probe keeps the overflow test in r1, freeing r0 for the
saturation limit. The four-byte IFS guards the following move only. -/
def subtractSizeCode : List UInt8 :=
  [0x0a, 0x1e, 0x09, 0x19, 0x28, 0x19, 0x81, 0x19, 0xa8, 0xbf, 0x38, 0x3f,
   0x31, 0xed, 0x00, 0x00, 0x20, 0x16, 0x80, 0x00]

/-- Return whether the move executes and the final value of r0.
Decode the shift with pi32v2-lean. Restrict all other instructions to
the measured forms. For the signed compare, see
[ifs.ge.ri.s12](https://github.com/jvitkauskas/pi32v2-isa/blob/701a76faf103d1889d9bdf67987b872899c27257/isa/pi32v2.toml#L15625-L15635). -/
def subtractSizeExec (bytes : List UInt8) (r : Pi32v2.Reg → Word) : Option (Bool × Word) := do
  let [0x0a, 0x1e, 0x09, 0x19, 0x28, 0x19, 0x81, 0x19, lo, hi, 0x38, 0x3f,
       0x31, 0xed, 0x00, 0x00, 0x20, 0x16, 0x80, 0x00] := bytes | none
  let shift ← Pi32v2.decode lo.toBitVec hi.toBitVec
  guard (shift.dest = 0 ∧ shift.source = 2)

  -- Both XORs need the original x. Overwrite r1 first to preserve x
  -- in r0, then combine the comparisons in r1 instead of r0.
  let r2 := r 0 - r 1
  let r1 := r 1 ^^^ r 0
  let r0 := r 0 ^^^ r2
  let r1 := r1 &&& r0

  -- The ASR and XOR prepare the limit. The second IFS halfword is
  -- zero, encoding one then instruction, no else, and a comparison
  -- with zero. A nonnegative r1 executes the move, replacing the limit.
  let r0 := r2.sshiftRight shift.amount ^^^ BitVec.intMin 32
  let move := !r1.msb
  return (move, if move then r2 else r0)

/-- The move runs exactly when signed subtraction does not overflow.
The other path retains the endpoint selected by the wrapped sign. -/
theorem subtract_size_overflow (r : Pi32v2.Reg → Word) :
    let overflow := (r 0).ssubOverflow (r 1)
    let z := r 0 - r 1
    subtractSizeExec subtractSizeCode r =
      some (!overflow, if overflow then Saturation.endpoint z else z) := by
  let x := r 0
  let y := r 1
  let z := x - y
  let comparisons := (y ^^^ x) &&& (x ^^^ z)
  change some (!comparisons.msb, if !comparisons.msb then z else Saturation.endpoint z) =
    some (!(x.ssubOverflow y), if x.ssubOverflow y then Saturation.endpoint z else z)

  -- The public lowering reverses the operands of AND to reuse r1.
  -- Its top bit is therefore the same one proved for the SAT window.
  have flag : comparisons.msb = x.ssubOverflow y := by
    unfold comparisons
    rw [BitVec.and_comm]
    exact Window.sub_bit x y
  rw [flag]
  cases x.ssubOverflow y <;> rfl

/-- MIN - 1 skips the move. Holding either argument fixed and changing
the other to zero executes it. Disclosing just one input cannot make
the predication independent of the remaining secret. -/
theorem subtract_size_observes_both :
    let moves := fun x y : Word =>
      let regs := fun i : Pi32v2.Reg => if i = 0 then x else if i = 1 then y else 0
      (subtractSizeExec subtractSizeCode regs).map Prod.fst
    moves (BitVec.intMin 32) 1 = some false ∧
    moves (BitVec.intMin 32) 0 = some true ∧ moves 0 1 = some true := by
  decide

/-- Discard the trace only for the return-value comparison used by Probe. -/
def subtractSizeResult (bytes : List UInt8) (r : Pi32v2.Reg → Word) : Option Int :=
  (subtractSizeExec bytes r).map fun output => output.2.toInt

/-- Both paths saturate the exact mathematical difference. -/
theorem subtract_size_correct (r : Pi32v2.Reg → Word) :
    subtractSizeResult subtractSizeCode r = some (clamp ((r 0).toInt - (r 1).toInt)) := by
  rw [subtractSizeResult, subtract_size_overflow]
  exact congrArg some (Saturation.sub_overflow (r 0) (r 1))

def subtractSizeProbe : Probe where
  name := "pi32v2/subtract_size"
  code := subtractSizeCode
  Regs := Pi32v2.Reg → Word
  result := subtractSizeResult
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_size_correct

end Superoptimize.Schedule
