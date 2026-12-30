import Saturation

/-!
# Can we saturate a difference without negating the subtrahend?

Subtracting MIN from MIN gives zero. Negating the second input with
saturation would instead add MAX to MIN and give -1. Keep both operands
intact and test for overflow on the wrapped difference itself.

The compiler may compute a mask from the three signs, read a signed
overflow flag, or retain an extra bit in a wider register. Compare
each result with subtraction in the integers followed by one clamp.
-/

set_option autoImplicit false

namespace Superoptimize.Saturation

/-- The sign of the minuend x must differ from the signs of both
the subtrahend y and the low result z. Arithmetic shift by 31 copies
this conjunction into every bit of a 32-bit mask. -/
def subMask (x y z : Word) : Word :=
  ((x ^^^ z) &&& (x ^^^ y)).sshiftRight 31

/-- The positive overflow case is nonnegative minus negative with a
negative result. Negative overflow reverses all three signs. These are
exactly the rows where the processor sets its signed overflow flag. -/
theorem sub_flag (x y : Word) :
    subMask x y (x - y) = if x.ssubOverflow y then BitVec.allOnes 32 else 0#32 := by
  -- Move the sign test inside the Boolean operations so that only the
  -- three input bits remain. No assumption about reachability is needed.
  have neg (z : Word) : z.toInt < 0 ↔ z.msb = true := by simp [BitVec.msb_eq_toInt]
  rw [subMask, sign, BitVec.ssubOverflow_eq]
  simp only [neg, BitVec.msb_and, BitVec.msb_xor]
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> decide

/-- Conditional selection on signed overflow chooses the correct
saturation limit, even when the unsigned subtraction also borrows. -/
theorem sub_overflow (x y : Word) :
    (if x.ssubOverflow y then endpoint (x - y) else x - y).toInt =
      clamp (x.toInt - y.toInt) := by
  -- A difference of two signed 32-bit words fits in 33 signed bits.
  -- The wrapped result can therefore differ by just one modulus,
  -- reversing the sign whenever overflow occurs.
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  have yl := BitVec.le_toInt y
  have yh := BitVec.toInt_lt (x := y)
  have zl := BitVec.le_toInt (x - y)
  have zh := BitVec.toInt_lt (x := x - y)
  have cases := wrap (x - y) (x.toInt - y.toInt) (by omega) (by omega) BitVec.toInt_sub
  simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, clamp]
  split
  · rw [correction]
    split <;> omega
  · omega

/-- The correction flips exactly the bits that differ from the
required endpoint, and only on signed overflow. -/
theorem sub_xor (x y : Word) :
    (xor (x - y) (subMask x y (x - y))).toInt = clamp (x.toInt - y.toInt) := by
  -- Regroup the inner XORs to expose the endpoint. An all-ones mask
  -- leaves two copies of the low result, which cancel each other.
  rw [← sub_overflow, sub_flag, xor, BitVec.xor_assoc, ← endpoint]
  split
  · rw [BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [BitVec.zero_and, BitVec.xor_zero]

/-- Complementary masks give the same value as conditional selection.
Their compiled instructions can expose different observations. -/
theorem sub_blend (x y : Word) :
    (blend (x - y) (subMask x y (x - y))).toInt = clamp (x.toInt - y.toInt) := by
  rw [← sub_overflow, sub_flag, blend]
  split
  · rw [BitVec.not_allOnes, BitVec.and_zero, BitVec.allOnes_and, BitVec.zero_xor]
  · rw [BitVec.not_zero, BitVec.and_allOnes, BitVec.zero_and, BitVec.xor_zero]

/-- Widen both operands before subtracting. The high word of the
exact difference supplies the sign mask for the common narrowing rule. -/
theorem wide_sub (x y : Word) :
    let q := x.signExtend 64 - y.signExtend 64
    (xor (q.setWidth 32) (narrowMask q)).toInt = clamp (x.toInt - y.toInt) := by
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  have yl := BitVec.le_toInt y
  have yh := BitVec.toInt_lt (x := y)
  let q := x.signExtend 64 - y.signExtend 64

  -- Each sign extension preserves the signed input, and the 33-bit
  -- bound makes reduction modulo 2^64 the identity.
  have value : q.toInt = x.toInt - y.toInt := by
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
      BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
      Int.bmod_eq_of_le (by omega) (by omega)]
  rw [← value]
  exact (narrow (by decide) q (by omega) (by omega)).1

end Superoptimize.Saturation
