import Arm
import Subtract

/-!
# How does Thumb-2 subtract with a borrow?

In the [Armv7-M probe](../../../superoptimize/thumbv7m/subtract.shk),
subtracting one from zero gives a low word of all ones. Both operand
signs are zero. SUBS clears C so that SBC subtracts an extra one from
the high word, recovering the exact signed difference of -1.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7m
open Arm
open Saturation (Word clamp)

def subtractCode : List UInt8 :=
  [0x80,0xb5, 0x6f,0x46, 0xc2,0x17, 0x40,0x1a, 0x62,0xeb,0xe1,0x71,
   0x80,0xea,0xe0,0x72, 0x81,0xea,0xe0,0x71, 0x82,0xf0,0x00,0x42,
   0x11,0x40, 0x48,0x40, 0x80,0xbd]

/-- SUBS clears C exactly when the unsigned subtraction borrows. -/
private def borrow (x y : Word) : Word := BitVec.ofNat 32 (if x.toNat < y.toNat then 1 else 0)

/-- Arm DDI 0403, SUBS T1 and SBC T2. Model the recorded 32-bit
instructions with their exact encodings and decode the short ASR,
AND, and EOR instructions. The only use of the flags is SBC. -/
def subtractResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x80,0xb5, 0x6f,0x46, a,b, 0x40,0x1a, 0x62,0xeb,0xe1,0x71,
       0x80,0xea,0xe0,0x72, 0x81,0xea,0xe0,0x71, 0x82,0xf0,0x00,0x42,
       c,d, e,f, 0x80,0xbd] := bytes | none

  -- Preserve the first sign before overwriting r0 with the low word.
  -- SBC subtracts the second sign and the inverse of the carry.
  let r ← narrow a b r
  let extra := borrow (r 0) (r 1)
  let r := write r 0 (r 0 - r 1)
  let r := write r 1 (r 2 - (r 1).sshiftRight 31 - extra)

  -- Both EOR.W instructions use ASR #31 on the low word. The first
  -- starts the correction and the second tests sign extension. Flip
  -- bit 31 to finish the correction, then apply it under that mask.
  let r := write r 2 (r 0 ^^^ (r 0).sshiftRight 31)
  let r := write r 1 (r 1 ^^^ (r 0).sshiftRight 31)
  let r := write r 2 (r 2 ^^^ BitVec.intMin 32)
  let r ← narrow c d r
  let r ← narrow e f r
  return (r 0).toInt

/-- Subtracting the sign extensions leaves the low 32 bits unchanged. -/
private theorem subs (x y : Word) :
    x - y = (x.signExtend 64 - y.signExtend 64).setWidth 32 := by
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_signExtend]
  repeat' split
  all_goals omega

/-- The difference of the upper halves comprises the replicated signs
and one possible borrow. Expand the two shifts into quotients and
separate the signs and the unsigned ordering of the original words. -/
private theorem sbc (x y : Word) :
    x.sshiftRight 31 - y.sshiftRight 31 - borrow x y =
      ((x.signExtend 64 - y.signExtend 64).sshiftRight 32).setWidth 32 := by
  apply BitVec.toNat_inj.mp
  simp only [borrow, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_sshiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_signExtend,
    BitVec.msb_eq_decide, decide_eq_true_eq]
  repeat' split
  all_goals omega

/-- Reassemble the two word operations before applying the shared
theorem for clipping a signed 64-bit difference. -/
theorem subtract_correct (r : Regs) :
    subtractResult subtractCode r = some (clamp ((r 0).toInt - (r 1).toInt)) := by
  let x := r 0
  let y := r 1
  let lo := x - y
  let hi := x.sshiftRight 31 - y.sshiftRight 31 - borrow x y
  change some ((lo ^^^ ((hi ^^^ lo.sshiftRight 31) &&&
    (lo ^^^ lo.sshiftRight 31 ^^^ BitVec.intMin 32))).toInt) = _
  dsimp only [lo, hi]
  rw [subs x y, sbc x y]
  exact congrArg some (Saturation.wide_sub x y)

def subtractProbe : Probe where
  name := "thumbv7m/subtract"
  code := subtractCode
  Regs := Regs
  result := subtractResult
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_correct

end Superoptimize.Thumbv7m
