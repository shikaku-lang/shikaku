import Arm

/-!
# How does Armv7-M clip a sum without QADD?

The [add_ct probe](../../../superoptimize/thumbv7m/mix.shk) chains
two additions with the carry flag to get a signed double-word sum.
The low word fits exactly when extending its sign reconstructs the
high word. Compare the two to decide which bits to flip.

As in the negate probe we assume a normal return and observe r0.
Only the carry passed from ADDS to ADC affects this result.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7m
open Arm
open Saturation (Word clamp)

def mixCode : List UInt8 :=
  [0x80,0xb5, 0x6f,0x46, 0xca,0x17, 0x09,0x18, 0x42,0xeb, 0xe0,0x70,
   0x81,0xea, 0xe1,0x72, 0x80,0xea, 0xe1,0x70, 0x82,0xf0, 0x00,0x42,
   0x10,0x40, 0x48,0x40, 0x80,0xbd]

/-- The unsigned sum is below 2^33, so its quotient by 2^32 is
exactly the bit written to C by ADDS. -/
private def carry (x y : Word) : Word :=
  BitVec.ofNat 32 ((x.toNat + y.toNat) / 2^32)

/-- Arm DDI 0403, ADC (register) T2 and EOR (register) T2. Both
use the same layout for Rn, Rd, and Rm. The second halfword fixes
the shift to ASR (type 2) by 31 (imm3 = 7 and imm2 = 3). -/
private def shifted (opcode : Nat) (op : Word → Word → Word)
    (a b c d : UInt8) (r : Regs) : Option Regs := do
  let first := half a b
  let second := half c d
  guard (first / 16 = opcode ∧ second / 4096 = 7 ∧ second / 16 % 16 = 14)
  let n := first % 16
  let m := second % 16
  let dst := second / 256 % 16
  guard (n < 4 ∧ m < 4 ∧ dst < 4)
  return write r dst (op (r n) ((r m).sshiftRight 31))

/-- Execute the arithmetic between PUSH, MOV, and POP. Fix the
ADDS and the modified immediate EOR to their exact encodings. -/
def mixResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x80,0xb5, 0x6f,0x46, a,b, 0x09,0x18, c,d,e,f,
       g,h,i,j, k,l,m,n, 0x82,0xf0, 0x00,0x42, p,q, s,t, 0x80,0xbd] := bytes | none

  -- Save the sign of y before ADDS r1, r1, r0 overwrites it.
  -- ADC consumes both sign words and the carry from the low sum.
  let r ← narrow a b r
  let flag := carry (r 1) (r 0)
  let r := write r 1 (r 1 + r 0)
  let r ← shifted 0xeb4 (fun u v => u + v + flag) c d e f r

  -- The two shifted XORs compare each half with the low sign.
  -- EOR r2, r2, #0x80000000 rotates 0x80 right by eight places
  -- to encode the sign bit. Flip it before masking the difference.
  let r ← shifted 0xea8 (· ^^^ ·) g h i j r
  let r ← shifted 0xea8 (· ^^^ ·) k l m n r
  let r := write r 2 (r 2 ^^^ BitVec.intMin 32)
  let r ← narrow p q r
  let r ← narrow s t r
  return (r 0).toInt

/-- ADDS keeps the sum modulo 2^32. Sign extension changes each
unsigned input by a multiple of that modulus. -/
private theorem adds (x y : Word) :
    y + x = (x.signExtend 64 + y.signExtend 64).setWidth 32 := by
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_signExtend]
  repeat' split
  all_goals omega

/-- Each operand contributes its replicated sign to the high word.
The carry accounts for the rest. Expand shifts as integer divisions
and distinguish the signs of the operands and their sum. -/
private theorem adc (x y : Word) :
    y.sshiftRight 31 + x.sshiftRight 31 + carry y x =
      ((x.signExtend 64 + y.signExtend 64).sshiftRight 32).setWidth 32 := by
  apply BitVec.toNat_inj.mp
  simp only [carry, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_sshiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_signExtend,
    BitVec.msb_eq_decide, decide_eq_true_eq]
  repeat' split
  all_goals omega

/-- The returned value is the clipped signed sum for all incoming
registers, including arbitrary scratch values. -/
theorem mix_correct (r : Regs) :
    mixResult mixCode r = some (clamp ((r 0).toInt + (r 1).toInt)) := by
  let x := r 0
  let y := r 1
  let lo := y + x
  let hi := y.sshiftRight 31 + x.sshiftRight 31 + carry y x
  change some ((((hi ^^^ lo.sshiftRight 31) &&&
    (lo ^^^ lo.sshiftRight 31 ^^^ BitVec.intMin 32)) ^^^ lo).toInt) = _
  -- Restore the two halves of the wide sum and put the XOR's
  -- operands in the order used by the shared clipping theorem.
  dsimp only [lo, hi]
  rw [adds x y, adc x y, BitVec.xor_comm]
  exact congrArg some (Saturation.wide_add x y)

def mixProbe : Probe where
  name := "thumbv7m/mix"
  code := mixCode
  Regs := Regs
  result := mixResult
  expected := fun r => clamp ((r 0).toInt + (r 1).toInt)
  correct := mix_correct

end Superoptimize.Thumbv7m
