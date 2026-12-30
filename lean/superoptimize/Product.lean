import Saturation

/-!
# When does a product need only a bitwise complement?

One sign bit and N fractional bits give a range from -1 through 1 - 2^-N.
For example, the signed 16-bit coefficient -32768 represents -1.
Scaling MIN by this coefficient gives 2^31, exactly one above MAX.
Clipping this result flips all 32 bits of its low word.

Can the same correction handle every overflow? Bound the rescaled
product before narrowing, including the floor taken by a signed shift.
This proof uses that bound. In particular, the correction cannot replace
the more general clipping rule for an arbitrary signed 33-bit value.
-/

set_option autoImplicit false

namespace Superoptimize.Saturation

/-- Widen before multiplying. A signed shift divides by 32768 and
rounds down, so a product of -1 gives -1 even after rescaling. -/
def product15 (x : Word) (y : BitVec 16) : BitVec 64 :=
  (x.signExtend 64 * y.signExtend 64).sshiftRight 15

/-- With a full signed word as coefficient the divisor is 2^31. -/
def product31 (x y : Word) : BitVec 64 :=
  (x.signExtend 64 * y.signExtend 64).sshiftRight 31

/-- Let d denote one unit as an integer coefficient. Enclose [-d, d)
in the closed interval [-d, d] so either sign gives the same bound. -/
private theorem bounds (x : Word) (y d : Int) (lo : -d ≤ y) (hi : y < d) :
    -(2^31) * d ≤ x.toInt * y ∧ x.toInt * y ≤ 2^31 * d := by
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  -- Multiplying the two bounds on x preserves their order for
  -- nonnegative y and reverses it for negative y.
  by_cases sign : 0 ≤ y
  · have lower := Int.mul_le_mul_of_nonneg_right xl sign
    have upper := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt xh) sign
    omega
  · have lower := Int.mul_le_mul_of_nonpos_right (Int.le_of_lt xh) (by omega : y ≤ 0)
    have upper := Int.mul_le_mul_of_nonpos_right xl (by omega : y ≤ 0)
    omega

/-- At most 32 bits per operand imply a product of magnitude at most
2^62. Sign extension and multiplication therefore preserve the exact
integer values throughout the 64-bit computation. -/
private theorem exact_mul {w : Nat} (x : Word) (y : BitVec w) (h : w ≤ 32) :
    (x.signExtend 64 * y.signExtend 64).toInt = x.toInt * y.toInt := by
  have yl := BitVec.le_toInt (y.signExtend 32)
  have yh := BitVec.toInt_lt (x := y.signExtend 32)
  rw [BitVec.toInt_signExtend_of_le h] at yl yh
  have range := bounds x y.toInt (2^31) yl yh
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
    BitVec.toInt_signExtend_of_le (by omega : w ≤ 64), Int.bmod_eq_of_le (by omega) (by omega)]

/-- The Q15 rescaling computes the floor of the exact ratio. -/
theorem product15_value (x : Word) (y : BitVec 16) :
    (product15 x y).toInt = x.toInt * y.toInt / 32768 := by
  rw [product15, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, exact_mul x y (by decide)]
  rfl

/-- The Q31 rescaling uses the same rounding rule. -/
theorem product31_value (x y : Word) :
    (product31 x y).toInt = x.toInt * y.toInt / 2147483648 := by
  rw [product31, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, exact_mul x y (by decide)]
  rfl

/-- Both ends of the product interval are exact multiples of d.
Taking the floor after division thus preserves the lower and upper
bounds, leaving 2^31 as the only unrepresentable output. -/
private theorem scaled_bounds (x : Word) (y d : Int) (pos : 0 < d) (lo : -d ≤ y) (hi : y < d) :
    -(2^31) ≤ x.toInt * y / d ∧ x.toInt * y / d ≤ 2^31 := by
  have range := bounds x y d lo hi
  exact ⟨Int.le_ediv_of_mul_le pos range.1, Int.ediv_le_of_le_mul pos range.2⟩

/-- Which input pair actually reaches 2^31? A nonnegative coefficient
is strictly less than d. For a negative coefficient the upper bound
can be tight only at -d, leaving x equal to MIN. -/
private theorem overflow_iff (x : Word) (y d : Int) (pos : 0 < d) (lo : -d ≤ y) (hi : y < d) :
    x.toInt * y / d > 2147483647 ↔ x.toInt = -(2^31) ∧ y = -d := by
  constructor
  · intro overflow
    have xl := BitVec.le_toInt x
    have xh := BitVec.toInt_lt (x := x)
    have large : 2^31 * d ≤ x.toInt * y :=
      (Int.le_ediv_iff_mul_le pos).mp (by omega)
    by_cases sign : 0 ≤ y
    · have upper := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt xh) sign
      omega
    · have upper := Int.mul_le_mul_of_nonpos_right xl (by omega : y ≤ 0)
      have min_y : y = -d := by omega
      -- At -d the quotient is exactly -x. Cancel the positive
      -- denominator to recover the bound on x from below and above.
      rw [min_y, Int.mul_neg] at large
      have min_x := Int.le_of_mul_le_mul_right
        (show x.toInt * d ≤ -(2^31) * d by omega) pos
      omega
  · rintro ⟨hx, hy⟩
    rw [hx, hy, Int.neg_mul_neg, Int.mul_ediv_cancel _ (by omega)]
    decide

/-- Q15 reaches the upper limit plus one exactly at the two minima. -/
theorem product15_overflow (x : Word) (y : BitVec 16) :
    (product15 x y).toInt > 2147483647 ↔ x = BitVec.intMin 32 ∧ y = BitVec.intMin 16 := by
  rw [product15_value, overflow_iff x y.toInt 32768 (by decide) (BitVec.le_toInt y) BitVec.toInt_lt,
    ← BitVec.toInt_inj (x := x), ← BitVec.toInt_inj (x := y)]
  rfl

/-- Q31 has the same exceptional pair at the wider coefficient width. -/
theorem product31_overflow (x y : Word) :
    (product31 x y).toInt > 2147483647 ↔ x = BitVec.intMin 32 ∧ y = BitVec.intMin 32 := by
  rw [product31_value, overflow_iff x y.toInt 2147483648 (by decide) (BitVec.le_toInt y) BitVec.toInt_lt,
    ← BitVec.toInt_inj (x := x), ← BitVec.toInt_inj (x := y)]
  rfl

/-- The high word equals the low sign extended across a word whenever
the result fits. At exactly 2^31 the masks disagree in every bit. -/
private theorem correct_product (q : BitVec 64)
    (range : -(2^31) ≤ q.toInt ∧ q.toInt ≤ 2^31) :
    (q.setWidth 32 ^^^ narrowMask q).toInt = clamp q.toInt := by
  -- At the one overflowing value, low = MIN and high = 0. XOR with
  -- the mismatch mask produces the complement of MIN, namely MAX.
  by_cases edge : q.toInt = 2^31
  · have same : q = 2147483648#64 := BitVec.eq_of_toInt_eq edge
    rw [same]
    decide

  -- Otherwise the low word is exact. Division by 2^32 gives -1 or
  -- zero according to its sign, so both halves supply the same mask.
  have low : (q.setWidth 32).toInt = q.toInt := by
    rw [lowWord (by decide) q, Int.bmod_eq_of_le (by omega) (by omega)]
  have high : (q.sshiftRight 32).setWidth 32 = (q.setWidth 32).sshiftRight 31 := by
    apply BitVec.eq_of_toInt_eq
    rw [lowWord (by decide), BitVec.toInt_sshiftRight, BitVec.toInt_sshiftRight,
      Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow, low,
      Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  rw [narrowMask, high, BitVec.xor_self, BitVec.xor_zero, low, clamp]
  omega

/-- A comparison with MAX suffices because no result drops below MIN. -/
private theorem upper_limit (q : Int) (lo : -(2^31) ≤ q) :
    (if q > 2147483647 then 2147483647 else q) = clamp q := by
  unfold clamp
  split <;> omega

/-- The signed 16-bit coefficient permits either the simple high-word
correction or an upper-limit comparison. -/
theorem product15_mask (x : Word) (y : BitVec 16) :
    let q := product15 x y
    (q.setWidth 32 ^^^ narrowMask q).toInt = clamp (x.toInt * y.toInt / 32768) := by
  rw [← product15_value]
  apply correct_product
  rw [product15_value]
  exact scaled_bounds x y.toInt 32768 (by decide) (BitVec.le_toInt y) BitVec.toInt_lt

/-- The upper-limit comparison also suffices for every Q15 input. -/
theorem product15_clamp (x : Word) (y : BitVec 16) :
    let q := product15 x y
    (if q.toInt > 2147483647 then 2147483647 else q.toInt) = clamp (x.toInt * y.toInt / 32768) := by
  dsimp only
  rw [product15_value]
  exact upper_limit _ (scaled_bounds x y.toInt 32768 (by decide) (BitVec.le_toInt y) BitVec.toInt_lt).1

/-- The signed 32-bit coefficient has the same range after dividing
by 2^31, so the same two corrections apply. -/
theorem product31_mask (x y : Word) :
    let q := product31 x y
    (q.setWidth 32 ^^^ narrowMask q).toInt = clamp (x.toInt * y.toInt / 2147483648) := by
  rw [← product31_value]
  apply correct_product
  rw [product31_value]
  exact scaled_bounds x y.toInt 2147483648 (by decide) (BitVec.le_toInt y) BitVec.toInt_lt

/-- The upper-limit comparison also suffices for every Q31 input. -/
theorem product31_clamp (x y : Word) :
    let q := product31 x y
    (if q.toInt > 2147483647 then 2147483647 else q.toInt) = clamp (x.toInt * y.toInt / 2147483648) := by
  dsimp only
  rw [product31_value]
  exact upper_limit _ (scaled_bounds x y.toInt 2147483648 (by decide) (BitVec.le_toInt y) BitVec.toInt_lt).1

end Superoptimize.Saturation

/-! ## Reconstructing the shifted product from two registers

A multiplier can leave its high and low halves in separate registers.
The following identities recover the quotient and correction bits from
those halves for both Arm and RISC-V.
-/

namespace Superoptimize.Product
open Saturation (Word)

/-- The high register holds bits 32 through 63 of p. -/
def high (p : BitVec 64) : Word := (p.sshiftRight 32).setWidth 32

/-- For output bit i below 32 - n, a logical right shift reads bit
n + i of the low word. At and above the boundary a left shift reads
bit i - (32 - n) of the high word, again bit n + i of the product. -/
theorem join (p : BitVec 64) (n : Nat) (h : n < 32) :
    (p.setWidth 32 >>> n ||| high p <<< (32 - n)) = (p.sshiftRight n).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases lo : i < 32 - n
  · simp [high, BitVec.getLsbD_sshiftRight, hi, lo, show n + i < 32 by omega,
      show n + i < 64 by omega, show ¬64 ≤ i by omega]
  · simp [high, BitVec.getLsbD_sshiftRight, hi, lo, show ¬n + i < 32 by omega,
      show n + i < 64 by omega, show ¬64 ≤ i by omega, show ¬64 ≤ i - (32 - n) by omega,
      show 32 + (i - (32 - n)) = n + i by omega]

/-- The high word of the shifted product comes entirely from the
original high word. An arithmetic right shift fills the remaining
positions with bit 63. -/
theorem upper (p : BitVec 64) (n : Nat) :
    (high p).sshiftRight n = high (p.sshiftRight n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [high, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_setWidth,
    BitVec.msb_eq_getLsbD_last]
  by_cases lo : n + i < 32
  · simp [hi, lo, show ¬32 ≤ i by omega, show 32 + i < 64 by omega,
      show 32 + (n + i) < 64 by omega, show ¬64 ≤ n + i by omega,
      show ¬64 ≤ i by omega, show ¬64 ≤ 32 + i by omega,
      show n + (32 + i) = 32 + (n + i) by omega]
  · simp [hi, lo, show ¬32 ≤ i by omega, show 32 + i < 64 by omega,
      show ¬n + (32 + i) < 64 by omega, show ¬64 ≤ i by omega,
      show ¬64 ≤ 32 + i by omega]

/-- At least one bit has left the low word, so its logical shift
cannot supply the result sign. A left shift of the high word suffices. -/
theorem lowSign (p : BitVec 64) (n : Nat) (pos : 0 < n) (lt : n < 32) :
    (high p <<< (32 - n)).sshiftRight 31 = ((p.sshiftRight n).setWidth 32).sshiftRight 31 := by
  rw [← join p n lt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    show ¬n + (31 + i) < 32 by omega, show ¬n + (32 - 1) < 32 by omega]
  simp

/-- For 31 fractional bits, one XOR followed by a signed shift broadcasts the
disagreement between the sign of the quotient and bit 31. -/
theorem broadcast (x y : Word) :
    (x ^^^ y).sshiftRight 31 = x.sshiftRight 31 ^^^ y.sshiftRight 31 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_xor, BitVec.msb_xor,
    show ¬32 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
  split <;> rfl

/-- A signed halfword can be widened to 32 bits before multiplication.
The two sign extensions preserve its signed value. -/
theorem sxth (y : BitVec 16) :
    (y.signExtend 32).signExtend 64 = y.signExtend 64 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
    BitVec.toInt_signExtend_of_le (by decide : 16 ≤ 32),
    BitVec.toInt_signExtend_of_le (by decide : 16 ≤ 64)]

end Superoptimize.Product
