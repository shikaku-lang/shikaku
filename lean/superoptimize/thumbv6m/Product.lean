import Arm
import Subtract
import riscv.Halving

/-!
# Can Thumb-1 multiply by a signed fraction without a helper?

The [Q31 probe](../../../superoptimize/thumbv6m/product31.shk) consumes
fractional bits from low to high. It averages the partial value with
either x or zero. A negative coefficient then contributes one final
subtraction. The [Q15 probe](../../../superoptimize/thumbv6m/product15.shk)
first shifts its coefficient left by 16, leaving sixteen zero terms.

Two averages fit in each pass except the last. A one-bit counter in r3
rotates right by 30, advancing left by two. Only this counter controls
the exit. We observe r0 and the number of passes through the loop,
assuming a valid stack and a normal return. The frame saves and restores
r4 through r7 and the return address. No data accesses occur in the loop.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv6m
open Arm
open Saturation (Word clamp)
open RiscV.Halving (mean mask fraction)

private def header : List UInt8 := [0xf0,0xb5, 0x03,0xaf]

private def body : List UInt8 :=
  [0x01,0x22, 0x00,0x24, 0x13,0x46,
   0x0d,0x46, 0x15,0x40, 0x6d,0x42, 0x05,0x40, 0x2e,0x46, 0x26,0x40, 0x65,0x40,
   0x6c,0x10, 0x34,0x19, 0x95,0x07, 0xab,0x42, 0x0b,0xd0,
   0x8d,0x07, 0xed,0x17, 0x05,0x40, 0x2e,0x46, 0x26,0x40, 0x65,0x40, 0x6c,0x10,
   0x34,0x19, 0x1e,0x25, 0xeb,0x41, 0x89,0x10, 0xe7,0xe7]

private def tail : List UInt8 :=
  [0x4a,0x10, 0x02,0x40, 0xa1,0x1a, 0xc8,0x17, 0x48,0x40, 0x01,0x23, 0xdb,0x07,
   0x43,0x40, 0x62,0x40, 0x4c,0x40, 0x14,0x40, 0xe0,0x17, 0x18,0x40, 0x48,0x40, 0xf0,0xbd]

def product15Code := header ++ [0x09,0x04] ++ body ++ tail
def product31Code := header ++ body ++ tail

/-- ASRS r2, r1, #1 consumes the remaining sign bit. SUBS subtracts
the selected operand in r2 from the accumulated fraction in r4.
ASR, EOR, and the sign-bit literal form the XOR correction. -/
private def finish (x bits part : Word) : Int :=
  let r2 := bits.sshiftRight 1 &&& x
  let r1 := part - r2
  let r0 := r1.sshiftRight 31 ^^^ r1
  let r3 := (1#32 <<< 31) ^^^ r0
  let r2 := r2 ^^^ part
  let r4 := (part ^^^ r1) &&& r2
  ((r4.sshiftRight 31 &&& r3) ^^^ r1).toInt

/-- The register order differs from the standalone subtraction.
Commute the two-address XORs to use the common theorem. -/
private theorem finish_correct (x bits part : Word) :
    finish x bits part = clamp (part.toInt - (bits.sshiftRight 1 &&& x).toInt) := by
  let y := bits.sshiftRight 1 &&& x
  let z := part - y
  let delta := BitVec.intMin 32 ^^^ (z.sshiftRight 31 ^^^ z)
  change ((((part ^^^ z) &&& (y ^^^ part)).sshiftRight 31 &&& delta) ^^^ z).toInt = _
  dsimp only [delta]
  rw [BitVec.xor_comm y part, BitVec.xor_comm (z.sshiftRight 31),
    BitVec.xor_comm (BitVec.intMin 32), BitVec.xor_comm _ z]
  exact Saturation.sub_xor part y

/-- Live registers at the loop head are r0 = x, r1 = bits, r2 = 1,
r3 = counter, and r4 = part. Each average computes the common bits
plus half the XOR, rounding down. Fuel exhaustion rejects the run. -/
private def loop (x : Word) (rotate : Nat) : Nat → Word → Word → Word → Option (Int × Nat)
  | 0, _, _, _ => none
  | n + 1, bits, counter, part =>
    -- AND and RSBS broadcast the low bit to select x. Test the
    -- counter immediately after adding this term to the average.
    let term := (0#32 - (bits &&& 1#32)) &&& x
    let part := (term &&& part) + (term ^^^ part).sshiftRight 1
    if counter = (1#32 <<< 30) then some (finish x bits part, 16 - n)
    else
      -- LSLS and ASRS broadcast bit one. The second average uses
      -- that mask before RORS and ASRS prepare the next pair.
      let term := (bits <<< 30).sshiftRight 31 &&& x
      let part := (term &&& part) + (term ^^^ part).sshiftRight 1
      loop x rotate n (bits.sshiftRight 2) (counter.rotateRight rotate) part

/-- Arm DDI 0419, Thumb instruction encodings. BEQ adds 2 * 11 to
PC + 4, skipping the next 24 bytes. B adds 2 * (-25) to PC + 4,
returning to MOV r5, r1. Check both displacements and decode the
MOVS immediate that supplies RORS. -/
def productResult (bytes : List UInt8) (r : Regs) : Option (Int × Nat) := do
  let 0xf0 :: 0xb5 :: 0x03 :: 0xaf :: code := bytes | none
  let (bits, code) := match code with
    | 0x09 :: 0x04 :: rest => (r 1 <<< 16, rest)
    | _ => (r 1, code)
  let 0x01 :: 0x22 :: 0x00 :: 0x24 :: 0x13 :: 0x46 :: rest := code | none
  let 0x0d :: 0x46 :: 0x15 :: 0x40 :: 0x6d :: 0x42 :: 0x05 :: 0x40 ::
      0x2e :: 0x46 :: 0x26 :: 0x40 :: 0x65 :: 0x40 :: 0x6c :: 0x10 ::
      0x34 :: 0x19 :: 0x95 :: 0x07 :: 0xab :: 0x42 :: 0x0b :: 0xd0 :: rest := rest | none
  let 0x8d :: 0x07 :: 0xed :: 0x17 :: 0x05 :: 0x40 :: 0x2e :: 0x46 ::
      0x26 :: 0x40 :: 0x65 :: 0x40 :: 0x6c :: 0x10 :: 0x34 :: 0x19 ::
      rotate :: 0x25 :: 0xeb :: 0x41 :: 0x89 :: 0x10 :: 0xe7 :: 0xe7 :: rest := rest | none
  let 0x4a :: 0x10 :: 0x02 :: 0x40 :: 0xa1 :: 0x1a :: 0xc8 :: 0x17 ::
      0x48 :: 0x40 :: 0x01 :: 0x23 :: 0xdb :: 0x07 :: 0x43 :: 0x40 :: rest := rest | none
  let [0x62,0x40, 0x4c,0x40, 0x14,0x40, 0xe0,0x17, 0x18,0x40, 0x48,0x40, 0xf0,0xbd] := rest | none
  loop (r 0) rotate.toNat 16 bits 1#32 0#32

/-- RSBS from zero turns a low bit of one into all ones. Verify the
same broadcast by moving the bit into the sign position first. -/
private theorem negateBit (v : Word) :
    0#32 - (v &&& 1#32) = (v <<< 31).sshiftRight 31 := by
  have msb : (v <<< 31).msb = decide (v.toNat % 2 = 1) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp [BitVec.getLsbD]
  rw [BitVec.msb_eq_toInt, decide_eq_decide] at msb
  simp only [Saturation.sign, msb]
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_one (by decide),
    Nat.and_one_is_mod, BitVec.toNat_zero]
  split
  · rw [BitVec.toNat_allOnes]
    omega
  · rw [BitVec.toNat_zero]
    omega

/-- After shifting away i bits, the next two selections use original
bits i and i+1. Position k is 0 or 1 here. -/
private theorem selectBit (y : Word) (i k : Nat) (h : i + k < 31) :
    ((y.sshiftRight i) <<< (31 - k)).sshiftRight 31 = mask y (i + k) := by
  unfold mask
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_shiftLeft]
  by_cases e : j = 0
  · subst j
    simp [show 31 - (31 - k) = k by omega, show 31 - (31 - (i + k)) = i + k by omega,
      show ¬31 < 31 - k by omega, show ¬31 < 31 - (i + k) by omega,
      show ¬32 ≤ k by omega, show i + k < 32 by omega]
  · simp [show ¬31 + j < 32 by omega, show 31 - (31 - k) = k by omega,
      show 31 - (31 - (i + k)) = i + k by omega,
      show ¬31 < 31 - k by omega, show ¬31 < 31 - (i + k) by omega,
      show ¬32 ≤ k by omega, show i + k < 32 by omega]

private def tick (i : Nat) : Word := 1#32 <<< i

/-- All possible counter values are public. Exhaust the 31 possible
bit positions to establish both the branch test and the next rotation. -/
private theorem counter (i : Nat) (h : i < 31) :
    (tick i = (1#32 <<< 30) ↔ i = 30) ∧
    (i < 29 → (tick i).rotateRight 30 = tick (i + 2)) := by
  have table : ∀ j : Fin 31, (tick j.val = (1#32 <<< 30) ↔ j.val = 30) ∧
      (j.val < 29 → (tick j.val).rotateRight 30 = tick (j.val + 2)) := by decide
  exact table ⟨i, h⟩

/-- If n passes remain, the loop has consumed i = 32 - 2n bits.
It takes exactly sixteen passes, stopping after bit 30 of the input. -/
private theorem complete (x y : Word) (n i : Nat) (left : 2*n + i = 32) (pos : 0 < n) :
    loop x 30 n (y.sshiftRight i) (tick i) (fraction x y i) =
      some (clamp ((fraction x y 31).toInt - (mask y 31 &&& x).toInt), 16) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨test, next⟩ := counter i (by omega)
    rw [loop, negateBit, selectBit y i 0 (by omega)]
    simp only [test]
    split
    · -- One final average leaves the sign to be subtracted.
      subst i
      have done : n = 0 := by omega
      rw [finish_correct, ← BitVec.sshiftRight_add, done,
        show mask y 31 = y.sshiftRight 31 by simp [mask]]
      rfl
    · -- The next pass starts two bits later with both terms included.
      rw [selectBit y i 1 (by omega), next (by omega), ← BitVec.sshiftRight_add]
      exact ih (i + 2) (by omega) (by omega)

/-- The aligned halfword supplies a coefficient with 16 low zeros. -/
theorem product15_correct (r : Regs) :
    productResult product15Code r =
      some (clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768), 16) := by
  rw [← RiscV.Halving.signed15]
  have all := complete (r 0) (r 1 <<< 16) 16 0 rfl (by decide)
  rw [BitVec.sshiftRight_zero] at all
  exact all

/-- The same accumulator handles all 31 fractional bits directly. -/
theorem product31_correct (r : Regs) :
    productResult product31Code r =
      some (clamp ((r 0).toInt * (r 1).toInt / 2147483648), 16) := by
  rw [← RiscV.Halving.signed31]
  have all := complete (r 0) (r 1) 16 0 rfl (by decide)
  rw [BitVec.sshiftRight_zero] at all
  exact all

def product15Probe : Probe where
  name := "thumbv6m/product15"
  code := product15Code
  Regs := Regs
  result := fun bytes r => (productResult bytes r).map Prod.fst
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)
  correct := fun r => congrArg (Option.map Prod.fst) (product15_correct r)

def product31Probe : Probe where
  name := "thumbv6m/product31"
  code := product31Code
  Regs := Regs
  result := fun bytes r => (productResult bytes r).map Prod.fst
  expected := fun r => clamp ((r 0).toInt * (r 1).toInt / 2147483648)
  correct := fun r => congrArg (Option.map Prod.fst) (product31_correct r)

end Superoptimize.Thumbv6m
