import x86.Saturate

/-!
# Why does the x86-64 scale probe use both SAR and SHR?

For x = -1 and factor = 64, the product divided by 128 rounds down
to -1. The [scale pattern](../../../superoptimize/x86_64/scale.shk)
requires an arithmetic shift for that division. The following shift
just moves bits 63..32 into positions 31..0, so it can be logical.
Only the low 32 bits of the incoming registers affect the result.
-/

set_option autoImplicit false

namespace Superoptimize.X86_64
open Saturation (clamp)

def scaleCode : List UInt8 :=
  [0x48,0x63,0xc7, 0x40,0x0f,0xb6,0xce, 0x48,0x0f,0xaf,0xc8,
   0x48,0xc1,0xf9,7, 0x48,0x89,0xca, 0x48,0xc1,0xea,32, 0x89,0xc8,
   0xc1,0xf8,31, 0x31,0xc2, 0x31,0xc8, 0x05,0,0,0,0x80, 0x21,0xd0, 0x31,0xc8, 0xc3]

/-- Intel SDM volume 2, MOVSXD, MOVZX, two-operand IMUL, SAR, and
SHR. Decode shift counts from the measured instruction forms. -/
def scaleResult (bytes : List UInt8) (r : X86.Regs) : Option Int := do
  -- MOVSXD widens EDI into RAX. The REX prefix on MOVZX selects
  -- SIL, the low byte of RSI. Writing ECX clears the high half of RCX.
  let 0x48 :: 0x63 :: 0xc7 :: 0x40 :: 0x0f :: 0xb6 :: 0xce ::
      0x48 :: 0x0f :: 0xaf :: 0xc8 :: 0x48 :: 0xc1 :: 0xf9 :: n :: rest := bytes | none
  let rax := (r 7).signExtend 64
  let rcx := BitVec.ofInt 64 ((r 6).setWidth 8).toNat
  let rcx := (rcx * rax).sshiftRight (n.toNat % 64)

  -- Copy RCX into RDX before extracting the high word. The mask
  -- below uses only EDX, so SHR's upper zero bits do not matter.
  let [0x48,0x89,0xca, 0x48,0xc1,0xea,k, 0x89,0xc8,
       0xc1,0xf8,s, 0x31,0xc2, 0x31,0xc8, 0x05,0,0,0,0x80, 0x21,0xd0, 0x31,0xc8, 0xc3] :=
    rest | none
  let edx := (rcx >>> (k.toNat % 64)).setWidth 32
  let ecx := rcx.setWidth 32

  -- Broadcast the sign of ECX into EAX, then XOR it into EDX to
  -- detect overflow. Flip the selected bits before returning EAX.
  let eax := ecx.sshiftRight (s.toNat % 32)
  let edx := edx ^^^ eax
  let eax := (eax ^^^ ecx) + BitVec.intMin 32
  return ((eax &&& edx) ^^^ ecx).toInt

/-- Taking the low 32 bits discards the entire region where SAR
and SHR by 32 can differ. -/
private theorem high (q : BitVec 64) :
    (q >>> 32).setWidth 32 = (q.sshiftRight 32).setWidth 32 := by
  -- Interpret the shifts as divisions and reduce the result modulo
  -- 2^32. Sign extension contributes a multiple of this modulus.
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sshiftRight,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  split <;> omega

/-- EAX holds the saturated result for every integer in EDI and unsigned
factor in SIL, independently of all scratch registers. -/
theorem scale_correct (r : X86.Regs) :
    scaleResult scaleCode r =
      some (clamp ((r 7).toInt * ((r 6).setWidth 8).toNat / 128)) := by
  let x := r 7
  let factor := (r 6).setWidth 8
  let q := (BitVec.ofInt 64 factor.toNat * x.signExtend 64).sshiftRight 7
  let lo := q.setWidth 32
  let hi := (q >>> 32).setWidth 32
  let sign := lo.sshiftRight 31
  change some ((((sign ^^^ lo) + BitVec.intMin 32) &&& (hi ^^^ sign)) ^^^ lo).toInt = _

  -- The final XOR and the multiply take their operands in the
  -- opposite order from the shared rule. Restore both orders and
  -- use the high-word identity to recover its two input words.
  dsimp only [sign, lo, hi]
  rw [BitVec.xor_comm, high q]
  dsimp only [q]
  rw [BitVec.mul_comm]
  exact congrArg some (X86.finish_scale x factor)

def scaleProbe : Probe where
  name := "x86_64/scale"
  code := scaleCode
  Regs := X86.Regs
  result := scaleResult
  expected := fun r => clamp ((r 7).toInt * ((r 6).setWidth 8).toNat / 128)
  correct := scale_correct

end Superoptimize.X86_64
