import Probe
import Saturation

/-!
# Why does AArch64 compare the scaled product twice?

A factor of 255 represents 255/128. Scaling either signed endpoint
by this ratio leaves the 32-bit range. The
[scale probe](../../../superoptimize/aarch64/scale.shk) compares
the full 64-bit quotient against both limits before returning W0.

See Arm DDI 0602, A64 AND and ORR (immediate), SMADDL, SBFM, SUBS,
CSEL, MOVN, and RET. Use the signed comparisons defined by CMP
followed by CSEL GT or LT. Assume normal execution through RET X30.
-/

set_option autoImplicit false

namespace Superoptimize.AArch64
open Saturation (clamp)

def scaleCode : List UInt8 :=
  [0x28,0x1c,0x40,0x92, 0xe9,0x83,0x61,0xb2, 0x08,0x7d,0x20,0x9b,
   0x08,0xfd,0x47,0x93, 0x1f,0x01,0x09,0xeb, 0x08,0xc1,0x89,0x9a,
   0x09,0x00,0xb0,0x12, 0x1f,0x01,0x09,0xeb, 0x00,0xb1,0x89,0x9a,
   0xc0,0x03,0x5f,0xd6]

/-- The first MOV is ORR with XZR and 33 ones in bits 63..31.
The second is MOVN W9, #0x8000, LSL #16. Writing W9 clears the
high half of X9, so the second comparison uses a positive bound. -/
private def selectLimits (q : BitVec 64) : BitVec 64 :=
  let x9 := 0xffffffff80000000#64
  let x8 := if q.toInt > x9.toInt then q else x9
  let x9 := (~~~0x80000000#32).setWidth 64
  if x8.toInt < x9.toInt then x8 else x9

/-- Decode the ASR immediate and restrict all other bits to the
reviewed instruction forms and operands in little-endian order. -/
def scaleResult (bytes : List UInt8) (r : Nat → BitVec 64) : Option Int := do
  let 0x28 :: 0x1c :: 0x40 :: 0x92 :: 0xe9 :: 0x83 :: 0x61 :: 0xb2 ::
      0x08 :: 0x7d :: 0x20 :: 0x9b :: 0x08 :: 0xfd :: n :: 0x93 :: rest := bytes | none
  guard (64 ≤ n && n < 128)
  let [0x1f,0x01,0x09,0xeb, 0x08,0xc1,0x89,0x9a, 0x09,0x00,0xb0,0x12,
       0x1f,0x01,0x09,0xeb, 0x00,0xb1,0x89,0x9a, 0xc0,0x03,0x5f,0xd6] := rest | none

  -- AND ensures that signed SMULL sees a nonnegative factor in W8.
  -- SMULL adds XZR to the product, and ASR reads the low six bits
  -- of the third byte as its shift amount. Only W0 is observable.
  let w8 := (r 1 &&& 255#64).setWidth 32
  let w0 := (r 0).setWidth 32
  let x8 := (w8.signExtend 64 * w0.signExtend 64).sshiftRight (n.toNat % 64)
  return ((selectLimits x8).setWidth 32).toInt

/-- The masked multiplicand has no bits above bit seven. Narrowing
it to W8 and then sign-extending it preserves the unsigned byte. -/
private theorem factor_byte (x : BitVec 64) :
    ((x &&& 255#64).setWidth 32).signExtend 64 = BitVec.ofInt 64 (x.setWidth 8).toNat := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, BitVec.toInt_setWidth, BitVec.toNat_and,
    show (255#64).toNat = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toInt_ofInt, BitVec.toNat_setWidth, Nat.min_eq_right (by decide : 32 ≤ 64),
    Int.bmod_bmod, Int.bmod_eq_of_le (by omega) (by omega),
    Int.bmod_eq_of_le (by omega) (by omega)]

/-- The comparisons clip the signed quotient and prove that returning
only its low word preserves the result, including both endpoints. -/
private theorem selected (q : BitVec 64) :
    ((selectLimits q).setWidth 32).toInt = clamp q.toInt := by
  -- Reading W0 reduces X0 modulo 2^32. Since that modulus divides
  -- 2^64, we can reduce the signed value of X0 directly.
  rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd (by decide : 2^32 ∣ 2^64),
    ← BitVec.toInt_eq_toNat_bmod]
  have limits : (selectLimits q).toInt = clamp q.toInt := by
    simp only [selectLimits, apply_ite BitVec.toInt,
      show (0xffffffff80000000#64).toInt = -(2^31) by decide,
      show ((~~~0x80000000#32).setWidth 64).toInt = 2^31 - 1 by decide, clamp]
    repeat' split
    all_goals omega
  rw [limits, clamp, Int.bmod_eq_of_le (by omega) (by omega)]

/-- The signed integer in W0 and the low byte of X1 determine the
return value even when all the other input bits vary. -/
theorem scale_correct (r : Nat → BitVec 64) :
    scaleResult scaleCode r =
      some (clamp (((r 0).setWidth 32).toInt * ((r 1).setWidth 8).toNat / 128)) := by
  let w8 := (r 1 &&& 255#64).setWidth 32
  let w0 := (r 0).setWidth 32
  let q := (w8.signExtend 64 * w0.signExtend 64).sshiftRight 7
  change some ((selectLimits q).setWidth 32).toInt = _

  -- SMULL lists the factor first. Swap the factors to use the shared
  -- proof that ASR divides the exact signed product by 128.
  rw [selected]
  dsimp only [q, w8]
  rw [factor_byte, BitVec.mul_comm, ← Saturation.scaled]
  rfl

def scaleProbe : Probe where
  name := "aarch64/scale"
  code := scaleCode
  Regs := Nat → BitVec 64
  result := scaleResult
  expected := fun r => clamp (((r 0).setWidth 32).toInt * ((r 1).setWidth 8).toNat / 128)
  correct := scale_correct

end Superoptimize.AArch64
