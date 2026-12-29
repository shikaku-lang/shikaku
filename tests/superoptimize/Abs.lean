/-!
# When does a wrapping magnitude need correction?

For `x = -7`, `x.wrapping_abs()` and `x.saturating_abs()` both return
7. For the smallest signed 32-bit integer, negation wraps back to
the same negative number. Saturation must return the largest positive
number instead. Can we recognize that one case from the sign bit alone?

Model the macro's two corrections as 32-bit word operations. Compare
each returned value with the mathematical magnitude capped at the
largest representable result. This is a statement about the value of
the Rust expression. It assumes the stated word semantics and makes
no claim about instruction selection, flags, timing, or code size.
-/

set_option autoImplicit false

namespace Superoptimize.Abs

abbrev Word := BitVec 32

/-- A sign bit and 31 lower bits give the signed range from -2^31
through 2^31 - 1. First interpret the input as an unbounded integer,
so even the magnitude of -2^31 is representable before taking the
minimum. This is the result required by `i32::saturating_abs`. -/
def specification (x : Word) : Int :=
  min (x.toInt.natAbs : Int) (2^31 - 1)

/-- Word negation agrees with integer negation whenever the input
differs from the one value whose opposite exceeds the signed range. -/
private theorem neg (x : Word) (h : x ≠ BitVec.intMin 32) :
    (-x).toInt = -x.toInt := by
  -- Excluding the minimum makes the lower bound strict. Negating
  -- the resulting interval still leaves every value in range.
  have low := BitVec.le_toInt x
  have high := BitVec.toInt_lt (x := x)
  have bound : (BitVec.intMin 32).toInt = -(2^31) := by decide
  have ne := mt BitVec.eq_of_toInt_eq h

  -- Signed reduction modulo 2^32 therefore leaves the opposite
  -- unchanged. The two inequalities are the endpoints of that range.
  rw [BitVec.toInt_neg]
  apply Int.bmod_eq_of_le <;> omega

/-- The pi32v2 code observed for `wrapping_abs` subtracts the word
from zero, then selects the signed maximum of these two words.
At the minimum they tie. Otherwise the positive one wins, with
zero unchanged. This lemma models those two arithmetic operations. -/
theorem signed_max (x : Word) :
    (if x.slt (0 - x) then 0 - x else x) = x.abs := by
  -- BitVec.abs selects wrapping negation exactly for negative inputs.
  -- Isolate the tie at the minimum before replacing the word
  -- subtraction with ordinary integer negation in the comparison.
  rw [BitVec.abs_eq, BitVec.msb_eq_toInt]
  by_cases h : x = BitVec.intMin 32
  · subst x
    decide
  · simp [BitVec.slt_iff_toInt_lt, neg x h]
    split <;> split <;> first | rfl | omega

/-- Outside the exceptional case, the sign bit tells us when to
negate. The negation lemma then gives the mathematical magnitude. -/
private theorem magnitude (x : Word) (h : x ≠ BitVec.intMin 32) :
    x.abs.toInt = (x.toInt.natAbs : Int) := by
  rw [BitVec.abs_eq, BitVec.msb_eq_toInt]
  simp only [decide_eq_true_eq]
  split
  · rw [neg x h]
    omega
  · omega

/-- Shifting a nonnegative word arithmetically by 31 yields zero.
On signed integers this shift divides by 2^31 and rounds down. The
largest possible dividend here is one less than that divisor. -/
private theorem no_sign (y : Word) (h : 0 ≤ y.toInt) :
    y.sshiftRight 31 = 0#32 := by
  apply BitVec.eq_of_toInt_eq
  have high := BitVec.toInt_lt (x := y)
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_zero]
  omega

/-- A correction takes the wrapping magnitude and a mask. It suffices
to keep any value when the mask is zero and to change MIN to MAX
when the mask is all ones. No other pair can arise. -/
private theorem correct (finish : Word → Word → Word)
    (ordinary : ∀ y, finish y 0#32 = y)
    (saturation : finish (BitVec.intMin 32) (-1#32) = BitVec.intMax 32)
    (x : Word) : (finish x.abs (x.abs.sshiftRight 31)).toInt = specification x := by
  -- MIN wraps back to itself. Shifting its single set bit into the
  -- low position copies the sign through all 32 bits. In two's
  -- complement this mask is -1.
  by_cases h : x = BitVec.intMin 32
  · subst x
    have y : (BitVec.intMin 32).abs = BitVec.intMin 32 := by decide
    have mask : (BitVec.intMin 32).sshiftRight 31 = -1#32 := by decide
    rw [y, mask, saturation]
    decide

  -- Every other magnitude fits in the signed range. Its sign mask
  -- is zero, and the cap in the specification has no effect.
  · have y := magnitude x h
    have mask := no_sign x.abs (by omega)
    have high := BitVec.toInt_lt (x := x.abs)
    rw [mask, ordinary]
    unfold specification
    omega

/-- XOR with zero preserves a word. XOR with all ones complements
every bit, changing MIN's single high bit to 31 low bits, exactly MAX. -/
theorem xor_correct (x : Word) :
    (x.abs ^^^ x.abs.sshiftRight 31).toInt = specification x :=
  correct (· ^^^ ·) (fun _ => BitVec.xor_zero) (by decide) x

/-- Adding zero also preserves a word. Adding -1 to MIN wraps from
-2^31 - 1 to 2^31 - 1. Rust must use `wrapping_add` for this step. -/
theorem add_correct (x : Word) :
    (x.abs + x.abs.sshiftRight 31).toInt = specification x :=
  correct (· + ·) BitVec.add_zero (by decide) x

end Superoptimize.Abs
