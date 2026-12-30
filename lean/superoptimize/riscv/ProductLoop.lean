import Probe
import riscv.Halving
import riscv.Subtract

/-!
# Can RV32I multiply signed fractions without a helper?

The [Q31 probe](../../../superoptimize/rv32i/product31.shk) averages
a partial result with either x or zero for each fractional bit. The
[Q15 probe](../../../superoptimize/rv32i/product15.shk) first moves the
coefficient left by 16. For example, 0x4000 and 0x40000000 both mean
one half. Both probes then subtract x for a negative coefficient,
saturating only once, at the end.

The single branch compares a rotating one-bit counter with 2^30.
Prove that its first 30 comparisons differ and the last one matches
for every register file. No step reads or writes data memory. Assume
normal execution through the return. Timing is outside this model.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Saturation (Word clamp)
open Halving (fraction mean mask)

-- LI a2, 0 and LI a4, 1 initialize the accumulator and counter.
-- LUI a3, 0x40000 supplies the last counter value. Only Q15 needs
-- SLLI a1, a1, 16 to align its sign bit with the sign bit of Q31.
private def header (q15 : Bool) : List UInt8 :=
  [0x13,0x06,0x00,0x00] ++ (if q15 then [0x93,0x95,0x05,0x01] else []) ++
  [0x13,0x07,0x10,0x00, 0xb7,0x06,0x00,0x40]

private def body : List UInt8 :=
  [0x93,0x97,0xf5,0x01, 0x93,0xd7,0xf7,0x41, 0x13,0x08,0x07,0x00,
   0xb3,0xf7,0xa7,0x00, 0x33,0xf7,0xc7,0x00, 0x33,0xc6,0xc7,0x00,
   0x93,0x57,0xf8,0x01, 0x13,0x56,0x16,0x40, 0x33,0x06,0xc7,0x00,
   0x13,0x17,0x18,0x00, 0x33,0x67,0xf7,0x00, 0x93,0xd5,0x15,0x40]

private def back : List UInt8 := [0xe3,0x18,0xd8,0xfc]

private def finish : List UInt8 :=
  [0x33,0xf5,0xa5,0x00, 0xb3,0x05,0xa6,0x40, 0x33,0x45,0xc5,0x00,
   0x33,0xc6,0xc5,0x00, 0xb7,0x06,0x00,0x80, 0x33,0x75,0xa6,0x00,
   0x13,0xd6,0xf5,0x41, 0xb3,0xc6,0xd5,0x00, 0x33,0xc6,0xc6,0x00,
   0x13,0x55,0xf5,0x41, 0x33,0x75,0xc5,0x00, 0x33,0x45,0xb5,0x00,
   0x67,0x80,0x00,0x00]

def rv32iProduct15Code := header true ++ body ++ back ++ finish
def rv32iProduct31Code := header false ++ body ++ back ++ finish

/-- Decode a straight-line block of full-width instructions. The block
ends at the loop boundary and has no implicit return. -/
private def block : List UInt8 → Regs 32 → Option (Regs 32)
  | [], r => some r
  | a :: b :: c :: d :: rest, r => do
    let instruction := a.toNat + 256 * b.toNat + 65536 * (c.toNat + 256 * d.toNat)
    block rest (← full false instruction r)
  | _, _ => none

/-- Restrict the branch to BNE a6, a3, -48. At PC + 4 on the last
iteration, execute the subtraction and return both the result and the
number of iterations taken out of the budget of 31. Exhaustion rejects. -/
private def loop (step tail : List UInt8) : Nat → Regs 32 → Option (Int × Nat)
  | 0, _ => none
  | n + 1, r => do
    let s ← block step r
    if s 16 ≠ s 13 then loop step tail n s
    else return (← run false tail s, 31 - n)

/-- The branch's signed immediate has bits 12, 11, 10..5, and 4..1
equal to 1, 1, 62, and 8. Thus the offset is -4096 + 2048 + 1984 +
16 = -48, exactly the length of the block before the branch. -/
private def prepare (q15 : Bool) (bytes : List UInt8) (r : Regs 32) :
    Option (List UInt8 × List UInt8 × Regs 32) := do
  let size := if q15 then 16 else 12
  let s ← block (bytes.take size) r
  let rest := bytes.drop size
  let 0xe3 :: 0x18 :: 0xd8 :: 0xfc :: tail := rest.drop 48 | none
  return (rest.take 48, tail, s)

def rv32iProductResult (q15 : Bool) (bytes : List UInt8) (r : Regs 32) :
    Option (Int × Nat) :=
  (prepare q15 bytes r).bind fun (step, tail, s) => loop step tail 31 s

/-- The left shift moves a single set bit from i to i+1. Before
the last branch the counter is at most 2^30, so no bit wraps around. -/
private def tick (i : Nat) : Word := BitVec.ofNat 32 (2^i)

private theorem rotate (i : Nat) (h : i < 31) :
    (tick i <<< 1) ||| (tick i >>> 31) = tick (i + 1) := by
  have lt : 2^i < 2^31 := Nat.pow_lt_pow_right (by decide) h
  have hi : tick i >>> 31 = 0#32 := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, tick, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt lt]
    rfl
  rw [hi, BitVec.or_zero]
  apply BitVec.toNat_inj.mp
  simp only [tick, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2^i < 2^32 by omega), Nat.pow_succ 2 i]

private theorem stop (i : Nat) (h : i < 31) :
    tick i = tick 30 ↔ i = 30 := by
  by_cases e : i = 30
  · simp [e]
  have lt : 2^i < 2^30 := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · intro same
    have := congrArg BitVec.toNat same
    rw [tick, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change 2^i = 1073741824 at this
    omega
  · exact fun eq => False.elim (e eq)

/-- After i arithmetic shifts, the low bit of a1 is the original bit i.
Shifting it to the top and back broadcasts that bit to a full mask. -/
private theorem selectBit (y : Word) (i : Nat) (h : i < 31) :
    ((y.sshiftRight i) <<< 31).sshiftRight 31 = mask y i := by
  unfold mask
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_shiftLeft]
  by_cases e : k = 0
  · subst k
    simp [show i < 32 by omega, show 31 - (31 - i) = i by omega]
  · simp [show ¬ 31 < 31 - i by omega, show ¬ 31 + k < 32 by omega, show i < 32 by omega,
      show 31 - (31 - i) = i by omega]

/-- These are all the live registers at the head of the loop. In
particular, the branch depends on i alone, never on x or y. -/
private structure State (x y : Word) (i : Nat) (r : Regs 32) : Prop where
  input : r 10 = x
  bits : r 11 = y.sshiftRight i
  part : r 12 = fraction x y i
  limit : r 13 = tick 30
  counter : r 14 = tick i

/-- The decoded body saves the old counter in a6, computes the
current average in a2, and prepares the next counter and coefficient. -/
private theorem step (x y : Word) (i : Nat) (h : i < 31) (r : Regs 32)
    (state : State x y i r) :
    ∃ s, block body r = some s ∧ State x y (i + 1) s ∧ s 16 = tick i := by
  let s := (block body r).get (by rfl)
  refine ⟨s, rfl, ⟨state.input, ?_, ?_, state.limit, ?_⟩, state.counter⟩
  · change (r 11).sshiftRight 1 = _
    rw [state.bits, BitVec.sshiftRight_add]
  · change mean ((((r 11) <<< 31).sshiftRight 31) &&& r 10) (r 12) = _
    rw [state.bits, state.input, state.part, selectBit y i h, fraction]
  · change (r 14 <<< 1) ||| (r 14 >>> 31) = _
    rw [state.counter, rotate i h]

/-- The epilogue takes the accumulated fraction in a2, and subtracts
a0 only when a1 is a negative sign mask. The registers differ from
the standalone subtraction but the arithmetic is identical. -/
private theorem finish_value (r : Regs 32) :
    run false finish r = some (clamp ((r 12).toInt - (r 11 &&& r 10).toInt)) := by
  let x := r 12
  let y := r 11 &&& r 10
  let z := x - y
  change some (((((z ^^^ x) &&& (y ^^^ x)).sshiftRight 31) &&&
    (z ^^^ BitVec.intMin 32 ^^^ z.sshiftRight 31)) ^^^ z).toInt = _
  exact fullDifference x y

/-- With n iterations left, exactly 31 - n fractional bits have been
processed. The saved counter compares equal only on bit 30, leaving
the coefficient's sign in a1 and all 31 averages in a2. -/
private theorem complete (x y : Word) (n i : Nat) (r : Regs 32)
    (state : State x y i r) (left : n + i = 31) (pos : 0 < n) :
    loop body finish n r =
      some (clamp ((fraction x y 31).toInt - (mask y 31 &&& x).toInt), 31) := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    obtain ⟨s, ran, next, old⟩ := step x y i (by omega) r state
    rw [loop, ran]
    change (if s 16 ≠ s 13 then loop body finish n s
      else (run false finish s).bind (fun result => some (result, 31 - n))) = _
    simp only [old, next.limit, ne_eq, stop i (by omega)]
    split
    · exact ih (i + 1) s next (by omega) (by omega)
    · have last : i = 30 := by omega
      have done : n = 0 := by omega
      rw [finish_value, next.part, next.bits, next.input, last, done]
      simp [mask]

/-- Decode the prologue once, then apply the loop invariant without
unfolding the loop separately for each coefficient width. -/
private theorem prepared (q15 : Bool) (bytes : List UInt8) (r s : Regs 32)
    (ok : prepare q15 bytes r = some (body, finish, s)) :
    rv32iProductResult q15 bytes r = loop body finish 31 s := by
  rw [rv32iProductResult, ok]
  rfl

/-- With a Q31 coefficient the prologue leaves a1 untouched. -/
theorem rv32i_product31_correct (r : Regs 32) :
    rv32iProductResult false rv32iProduct31Code r =
      some (clamp ((r 10).toInt * (r 11).toInt / 2147483648), 31) := by
  let s := (block (header false) r).get (by rfl)
  have initial : State (r 10) (r 11) 0 s :=
    ⟨rfl, by change r 11 = _; simp, rfl, rfl, rfl⟩
  rw [← Halving.signed31, prepared false rv32iProduct31Code r s (by rfl)]
  exact complete (r 10) (r 11) 31 0 s initial rfl (by decide)

/-- With Q15 the prologue aligns the low 16 bits. Any incoming
high bits are discarded before the first average. -/
theorem rv32i_product15_correct (r : Regs 32) :
    rv32iProductResult true rv32iProduct15Code r =
      some (clamp ((r 10).toInt * ((r 11).setWidth 16).toInt / 32768), 31) := by
  let s := (block (header true) r).get (by rfl)
  have initial : State (r 10) (r 11 <<< 16) 0 s :=
    ⟨rfl, by change r 11 <<< 16 = _; simp, rfl, rfl, rfl⟩
  rw [← Halving.signed15, prepared true rv32iProduct15Code r s (by rfl)]
  exact complete (r 10) (r 11 <<< 16) 31 0 s initial rfl (by decide)

def rv32iProduct15Probe : Probe where
  name := "rv32i/product15"
  code := rv32iProduct15Code
  Regs := Regs 32
  result := fun bytes r => (rv32iProductResult true bytes r).map Prod.fst
  expected := fun r => clamp ((r 10).toInt * ((r 11).setWidth 16).toInt / 32768)
  correct := fun r => congrArg (Option.map Prod.fst) (rv32i_product15_correct r)

def rv32iProduct31Probe : Probe where
  name := "rv32i/product31"
  code := rv32iProduct31Code
  Regs := Regs 32
  result := fun bytes r => (rv32iProductResult false bytes r).map Prod.fst
  expected := fun r => clamp ((r 10).toInt * (r 11).toInt / 2147483648)
  correct := fun r => congrArg (Option.map Prod.fst) (rv32i_product31_correct r)

end Superoptimize.RiscV
