import Saturation

/-!
# How can RV32I scale an integer without multiplication?

To scale x by 3/128, first halve x, then average that result with x.
Five more halvings give the requested value, rounding down at each step.
Read the fractional bits from low to high. Keep each intermediate
in one signed word, even when the exact sum would overflow.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV.Halving
open Saturation (Word clamp)

/-- Decompose each word into disjoint bit sets. Only the shared
bits contribute twice, and the remaining bits give the XOR. -/
private theorem decompose {w : Nat} (x y : BitVec w) :
    x + y = ((x &&& y) + (x &&& y)) + (x ^^^ y) := by
  have splitWord (a b : BitVec w) : (a &&& b) + (a &&& ~~~b) = a := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      ext i h
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases a[i] <;> cases b[i] <;> decide
  have diff : (x &&& ~~~y) + (y &&& ~~~x) = x ^^^ y := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      ext i h
      simp only [BitVec.getElem_xor, BitVec.getElem_or, BitVec.getElem_and,
        BitVec.getElem_not, BitVec.getElem_zero]
      cases x[i] <;> cases y[i] <;> decide
  calc
    _ = ((x &&& y) + (x &&& ~~~y)) + ((y &&& x) + (y &&& ~~~x)) := by
        rw [splitWord, splitWord]
    _ = _ := by rw [BitVec.and_comm y x, ← diff]; ac_rfl

private theorem widen (x : Word) : (x.signExtend 64).toInt = x.toInt := by
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  rw [BitVec.toInt_signExtend, Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_eq_of_le (by omega) (by omega)]

/-- Sign-extend before applying the identity so that each intermediate
fits. The AND and XOR commute with replicating the sign bit. -/
private theorem exactSum (x y : Word) :
    x.toInt + y.toInt = 2 * (x &&& y).toInt + (x ^^^ y).toInt := by
  have hx := BitVec.le_toInt x
  have hx' := BitVec.toInt_lt (x := x)
  have hy := BitVec.le_toInt y
  have hy' := BitVec.toInt_lt (x := y)
  have ha := BitVec.le_toInt (x &&& y)
  have ha' := BitVec.toInt_lt (x := x &&& y)
  have hb := BitVec.le_toInt (x ^^^ y)
  have hb' := BitVec.toInt_lt (x := x ^^^ y)
  have eq := congrArg BitVec.toInt (decompose (x.signExtend 64) (y.signExtend 64))
  simp only [← BitVec.signExtend_and, ← BitVec.signExtend_xor, BitVec.toInt_add, widen] at eq
  rw [Int.bmod_eq_of_le (by omega) (by omega),
      Int.bmod_eq_of_le (n := (x &&& y).toInt + (x &&& y).toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)] at eq
  omega

def mean (a b : Word) : Word :=
  (a &&& b) + (a ^^^ b).sshiftRight 1

/-- Signed shift rounds down. The mean lies between its two inputs,
so reducing the last addition to a word preserves its value. -/
theorem mean_value (a b : Word) :
    (mean a b).toInt = (a.toInt + b.toInt) / 2 := by
  have lo := BitVec.le_toInt a
  have hi := BitVec.toInt_lt (x := a)
  have lo' := BitVec.le_toInt b
  have hi' := BitVec.toInt_lt (x := b)
  have eq := exactSum a b
  rw [mean, BitVec.toInt_add, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    Int.bmod_eq_of_le (by omega) (by omega)]
  omega


/-- The two shifts bring bit n into the sign position and broadcast
it. The RV32I probe ANDs this mask with the signed input. -/
def mask (y : Word) (n : Nat) : Word := (y <<< (31 - n)).sshiftRight 31

private theorem sign (v : Word) :
    v.sshiftRight 31 = if v.msb then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_toInt_eq
  have low := BitVec.le_toInt v
  have high := BitVec.toInt_lt (x := v)
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    BitVec.msb_eq_toInt]
  simp only [decide_eq_true_eq]
  split
  · rw [BitVec.toInt_allOnes]; omega
  · rw [BitVec.toInt_zero]; omega

private theorem mask_value (y : Word) (n : Nat) (h : n ≤ 31) :
    mask y n = if y.toNat / 2^n % 2 = 1 then BitVec.allOnes 32 else 0#32 := by
  rw [mask, sign, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  have lt : ¬ (32 - 1 < 31 - n) := by omega
  have sub : 32 - 1 - (31 - n) = n := by omega
  simp only [show 32 - 1 < 32 by decide, decide_true, lt, decide_false, sub, Bool.not_false, Bool.true_and, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem term (x y : Word) (n : Nat) (h : n ≤ 31) :
    (mask y n &&& x).toInt = x.toInt * (y.toNat / 2^n % 2 : Nat) := by
  rw [mask_value y n h]
  split
  next h => rw [h, BitVec.allOnes_and]; simp
  next h =>
    rw [show y.toNat / 2^n % 2 = 0 by omega, BitVec.zero_and]
    simp

/-- Process the fractional bits first. An average discards half of
the previous accumulator and adds half of the newly selected input. -/
def fraction (x y : Word) : Nat → Word
  | 0 => 0#32
  | n + 1 => mean (mask y n &&& x) (fraction x y n)

/-- After n averages the low n coefficient bits contribute exactly
their fraction of x, rounded down. At most 31 steps leave one bit for
the integral term, which can be positive or negative. -/
theorem fraction_value (x y : Word) (n : Nat) (h : n ≤ 31) :
    (fraction x y n).toInt = x.toInt * (y.toNat % 2^n : Nat) / 2^n := by
  induction n with
  | zero => simp [fraction]
  | succ n ih =>
    rw [fraction, mean_value, term x y n (by omega), ih (by omega)]
    -- The newly admitted bit contributes 2^n to the numerator.
    -- Factor it back out before dividing the rest by 2^n, then
    -- combine the nested floors. Both divisors are positive.
    have pos : 0 < (2 : Int)^n := Int.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mod_mul, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, show ((2 : Nat) : Int) = 2 by decide, Int.mul_add, Int.mul_comm ((2 : Int)^n),
      ← Int.mul_assoc, Int.pow_succ, ← Int.ediv_ediv_of_nonneg (by omega),
      Int.add_mul_ediv_right _ _ (by omega), Int.add_comm]

/-- Bit 7 contributes one copy of x. The ABI zero-extends the
factor byte, so no higher bit can affect the result. -/
theorem scaled (x y : Word) (h : y.toNat < 256) :
    (fraction x y 7).toInt + (mask y 7 &&& x).toInt = x.toInt * y.toNat / 128 := by
  have split : (y.toNat : Int) = ↑(y.toNat % 128) + ↑(y.toNat / 128 % 2) * 128 := by omega
  rw [fraction_value x y 7 (by decide), term x y 7 (by decide)]
  conv => rhs; rw [split, Int.mul_add, ← Int.mul_assoc, Int.add_mul_ediv_right _ _ (by decide)]
  rfl

/-- In a signed coefficient with 31 fractional bits, the top bit
contributes minus one copy of x. Keep this subtraction in the integers
until saturation, since subtracting MIN from zero gives MAX + 1. -/
theorem signed31 (x y : Word) :
    (fraction x y 31).toInt - (mask y 31 &&& x).toInt = x.toInt * y.toInt / 2147483648 := by
  -- Split off the sign bit with weight -2^31. Its contribution to the
  -- product is an exact multiple of the divisor, so it can pass through
  -- floor division without changing the fractional rounding.
  have split : y.toInt = ↑(y.toNat % 2^31 : Nat) - ↑(y.toNat / 2^31 % 2 : Nat) * 2^31 := by
    have bound := y.isLt
    unfold BitVec.toInt
    split <;> omega
  rw [fraction_value x y 31 (by decide), term x y 31 (by decide)]
  conv =>
    rhs
    rw [split, Int.mul_sub, ← Int.mul_assoc, show (2147483648 : Int) = 2^31 by decide,
      Int.sub_mul_ediv_right _ _ (by decide)]

/-- Left-aligning a 16-bit coefficient discards all higher input bits
and multiplies its signed value by 2^16. The quotient is unchanged
because 2^31 = 2^15 * 2^16. -/
theorem scaled15 (x y : Word) :
    x.toInt * (y <<< 16).toInt / 2147483648 = x.toInt * (y.setWidth 16).toInt / 32768 := by
  have align : (y <<< 16).toInt = (y.setWidth 16).toInt * 65536 := by
    -- In each width, use the nonnegative remainder and subtract the
    -- modulus if the sign bit is set. The shift preserves that bit.
    rw [BitVec.toInt_shiftLeft, Nat.shiftLeft_eq, BitVec.toInt_setWidth,
      Int.bmod_eq_emod, Int.bmod_eq_emod]
    split <;> split <;> omega
  rw [align, ← Int.mul_assoc, show (2147483648 : Int) = 32768 * 65536 by decide,
    Int.mul_ediv_mul_of_pos_left _ _ (by decide)]

/-- Use the same 31-step routine for signed 16-bit coefficients.
The first sixteen steps see zero and leave the accumulator at zero. -/
theorem signed15 (x y : Word) :
    (fraction x (y <<< 16) 31).toInt - (mask (y <<< 16) 31 &&& x).toInt =
      x.toInt * (y.setWidth 16).toInt / 32768 :=
  (signed31 x (y <<< 16)).trans (scaled15 x y)

/-- LLVM moves the first halving ahead of its mask. An all-zero
mask discards the shift, and an all-one mask preserves it. -/
def partialSum (x y : Word) : Nat → Word
  | 0 => mask y 0 &&& x.sshiftRight 1
  | n + 1 => mean (mask y (n + 1) &&& x) (partialSum x y n)

theorem partialSum_eq (x y : Word) (n : Nat) :
    partialSum x y n = fraction x y (n + 1) := by
  induction n with
  | zero =>
    rw [partialSum, fraction, fraction, mean, BitVec.and_zero,
      BitVec.xor_zero, BitVec.zero_add, mask_value _ _ (by decide)]
    split
    · simp only [BitVec.allOnes_and]
    · rw [BitVec.zero_and, BitVec.zero_and]; rfl
  | succ n ih => rw [partialSum, ih]; rfl

end Superoptimize.RiscV.Halving
