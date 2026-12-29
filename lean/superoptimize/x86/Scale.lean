import x86.Negate
import x86.Saturate

/-!
# How can i686 shift a 64-bit product in two instructions?

The [scale probe](../../../superoptimize/x86/scale.shk) multiplies a
signed integer by an unsigned byte, then divides by 128. For x = -1
and factor = 64 the exact product is -64. Rounding down must return -1.
The shift therefore needs sign bits from the upper half of the product.

Assume the stack accesses described in [Negate](Negate.lean) succeed.
The low byte of the second argument slot is the factor.
-/

set_option autoImplicit false

namespace Superoptimize.X86
open Saturation (Word clamp)

def scaleCode : List UInt8 :=
  [0x0f,0xb6,0x44,0x24,8, 0xf7,0x6c,0x24,4, 0x0f,0xac,0xd0,7,
   0xc1,0xfa,7, 0x89,0xc1, 0xc1,0xf9,31, 0x31,0xca, 0x31,0xc1,
   0x81,0xc1,0,0,0,0x80, 0x21,0xd1, 0x31,0xc8, 0xc3]

/-- Intel SDM volume 2, MOVZX, one-operand IMUL, SHRD, and SAR.
Decode the stack offsets and three shift counts. Restrict all other
fields to the measured instruction forms and registers. -/
def scaleResult (bytes : List UInt8) (r : Entry) : Option Int := do
  -- MOVZX leaves a nonnegative factor in EAX. Signed IMUL forms
  -- the full product in EDX:EAX, with x read from memory.
  let 0x0f :: 0xb6 :: 0x44 :: 0x24 :: a :: 0xf7 :: 0x6c :: 0x24 :: b :: rest :=
    bytes | none
  let factor := (r.load32 (r.regs 4 + a.toBitVec.signExtend 32)).setWidth 8
  let x := r.load32 (r.regs 4 + b.toBitVec.signExtend 32)
  let pair := BitVec.ofInt 64 factor.toNat * x.signExtend 64

  -- SHRD shifts the pair logically and writes only the low half.
  -- SAR shifts the original high half arithmetically.
  let [0x0f,0xac,0xd0,n, 0xc1,0xfa,k, 0x89,0xc1, 0xc1,0xf9,s, 0x31,0xca, 0x31,0xc1,
       0x81,0xc1,0,0,0,0x80, 0x21,0xd1, 0x31,0xc8, 0xc3] := rest | none
  let eax := (pair >>> (n.toNat % 32)).setWidth 32
  let edx := ((pair >>> 32).setWidth 32).sshiftRight (k.toNat % 32)

  -- MOV and SAR broadcast the low sign in ECX. XOR it into EDX
  -- to detect overflow, then form the masked correction in ECX.
  let ecx := eax.sshiftRight (s.toNat % 32)
  let edx := edx ^^^ ecx
  let ecx := (ecx ^^^ eax) + BitVec.intMin 32
  return (eax ^^^ (ecx &&& edx)).toInt

/-- SHRD can ignore sign fill because the high seven bits of a
64-bit shift lie outside its low 32 bits. SAR supplies precisely
the missing sign fill in the high half. -/
private theorem halves (p : BitVec 64) :
    (p >>> 7).setWidth 32 = (p.sshiftRight 7).setWidth 32 ∧
    ((p >>> 32).setWidth 32).sshiftRight 7 =
      ((p.sshiftRight 7).sshiftRight 32).setWidth 32 := by
  -- Express the shifts as divisions by powers of two and distinguish
  -- the two possible signs of the product.
  constructor <;> apply BitVec.toNat_inj.mp
  all_goals
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sshiftRight,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide,
      decide_eq_true_eq]
    repeat' split
    all_goals omega

/-- For every stack and register file, scale by the factor divided by
128, round down, then clip to the signed 32-bit range. -/
theorem scale_correct (r : Entry) :
    scaleResult scaleCode r = some (clamp ((r.load32 (r.regs 4 + 4)).toInt *
      ((r.load32 (r.regs 4 + 8)).setWidth 8).toNat / 128)) := by
  let x := r.load32 (r.regs 4 + 4)
  let factor := (r.load32 (r.regs 4 + 8)).setWidth 8
  let pair := BitVec.ofInt 64 factor.toNat * x.signExtend 64
  let lo := (pair >>> 7).setWidth 32
  let hi := ((pair >>> 32).setWidth 32).sshiftRight 7
  let sign := lo.sshiftRight 31
  change some (lo ^^^ (((sign ^^^ lo) + BitVec.intMin 32) &&& (hi ^^^ sign))).toInt = _

  -- Replace the two instruction results with halves of the signed
  -- quotient and restore the operand order of the shared scaling rule.
  dsimp only [sign, lo, hi]
  rw [(halves pair).1, (halves pair).2, show pair = _ from BitVec.mul_comm _ _]
  exact congrArg some (finish_scale x factor)

def scaleProbe : Probe where
  name := "x86/scale"
  code := scaleCode
  Regs := Entry
  result := scaleResult
  expected := fun r => clamp ((r.load32 (r.regs 4 + 4)).toInt *
    ((r.load32 (r.regs 4 + 8)).setWidth 8).toNat / 128)
  correct := scale_correct

end Superoptimize.X86
