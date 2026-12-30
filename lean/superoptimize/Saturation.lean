/-!
# Can two signed operations share a saturation rule?

Adding 1 to the largest signed 32-bit integer gives 2^31. Scaling
-2^31 by 128/128 leaves it unchanged. The low 32 bits are identical.
How can we tell which result needs to saturate?

Compare the two Rust corrections with an unbounded integer specification.
The exact result needs at most 33 signed bits. That bound makes the sign
of a wrapped word enough to recover the direction of overflow. Addition
and fixed-point multiplication each supply their own overflow mask.

These theorems concern returned values under the stated word semantics.
Instruction costs and observable traces require separate checks.
-/

set_option autoImplicit false

namespace Superoptimize.Saturation

abbrev Word := BitVec 32

/-- The signed endpoints differ in magnitude by one. Clip the exact
integer result only once, after any fixed-point rescaling. -/
def clamp (q : Int) : Int :=
  max (-(2^31)) (min q (2^31 - 1))

/-- On overflow the low word has the wrong sign. Replicate that sign
and flip just bit 31. All zeros become MIN and all ones become MAX. -/
def endpoint (z : Word) : Word :=
  z.sshiftRight 31 ^^^ BitVec.intMin 32

/-- XOR with the difference between the low word and the endpoint changes
exactly the bits on which they disagree, provided the mask allows it. -/
def xor (z m : Word) : Word :=
  z ^^^ (m &&& (z ^^^ z.sshiftRight 31 ^^^ BitVec.intMin 32))

/-- Complementary masks pass bits from exactly one of the two sources. -/
def blend (z m : Word) : Word :=
  (z &&& ~~~m) ^^^ (m &&& endpoint z)

/-- Arithmetic right shift divides by 2^31 and rounds down. The signed
range leaves only two quotients, -1 for negative words and 0 otherwise. -/
theorem sign (x : Word) :
    x.sshiftRight 31 = if x.toInt < 0 then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_toInt_eq
  have low := BitVec.le_toInt x
  have high := BitVec.toInt_lt (x := x)
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split
  · rw [BitVec.toInt_allOnes]
    omega
  · rw [BitVec.toInt_zero]
    omega

/-- Once the sign is known, each endpoint is a constant word. -/
theorem correction (z : Word) :
    (endpoint z).toInt = if z.toInt < 0 then 2^31 - 1 else -(2^31) := by
  rw [endpoint, sign]
  split <;> decide

/-- Let q be the exact signed 33-bit result and z its low 32 bits.
Signed reduction (bmod) can move q by at most one multiple of 2^32.
Below MIN the wrapped word is nonnegative. Above MAX it is negative. -/
theorem wrap (z : Word) (q : Int) (lo : -(2^32) ≤ q) (hi : q < 2^32)
    (hz : z.toInt = q.bmod (2^32)) :
    z.toInt = q ∨ (q < -(2^31) ∧ z.toInt = q + 2^32) ∨
      (2^31 ≤ q ∧ z.toInt = q - 2^32) := by
  -- Take the nonnegative remainder, then subtract 2^32 precisely
  -- when its high bit is set. The bounds on q exclude a second wrap.
  rw [Int.bmod_eq_emod] at hz
  split at hz <;> omega

/-- A mask m must be zero when z already represents q and all ones
otherwise. Under just this condition both corrections implement clamp. -/
private theorem select (z m : Word) (q : Int) (lo : -(2^32) ≤ q) (hi : q < 2^32)
    (hz : z.toInt = q.bmod (2^32))
    (hm : m = if z.toInt = q then 0#32 else BitVec.allOnes 32) :
    (xor z m).toInt = clamp q ∧ (blend z m).toInt = clamp q := by
  have low := BitVec.le_toInt z
  have high := BitVec.toInt_lt (x := z)
  have cases := wrap z q lo hi hz

  -- Regroup the left-associated XORs in the emitted Rust expression
  -- to expose the same endpoint that the blend uses directly.
  have difference : z ^^^ z.sshiftRight 31 ^^^ BitVec.intMin 32 = z ^^^ endpoint z :=
    BitVec.xor_assoc _ _ _
  rw [hm]
  unfold xor blend clamp
  rw [difference]
  split
  -- If q fits, both expressions keep z. Its signed range makes the
  -- lower and upper limits redundant.
  · simp only [BitVec.zero_and, BitVec.xor_zero, BitVec.not_zero, BitVec.and_allOnes]
    omega

  -- On overflow, the two copies of z cancel in the XOR expression.
  -- The blend masks out z. The wrap cases identify the correct endpoint.
  · simp only [BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor,
      BitVec.not_allOnes, BitVec.and_zero, correction]
    split <;> omega

/-- With opposite input signs the sum lies between the inputs. With
equal signs, overflow is exactly a change of sign. Each XOR compares
z with one input and AND requires both comparisons to find a change. -/
def addMask (x y z : Word) : Word :=
  ((z ^^^ x) &&& (z ^^^ y)).sshiftRight 31

private theorem differs (a b : Bool) : ((a ^^ b) = true) ↔ ¬ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

private theorem addition (x y : Word) :
    (xor (x + y) (addMask x y (x + y))).toInt = clamp (x.toInt + y.toInt) ∧
    (blend (x + y) (addMask x y (x + y))).toInt = clamp (x.toInt + y.toInt) := by
  -- A sum of two signed 32-bit inputs fits in 33 signed bits. The
  -- word addition in the mask preserves exactly the low 32 bits.
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  have yl := BitVec.le_toInt y
  have yh := BitVec.toInt_lt (x := y)
  have lo : -(2^32) ≤ x.toInt + y.toInt := by omega
  have hi : x.toInt + y.toInt < 2^32 := by omega
  have cases := wrap (x + y) _ lo hi (BitVec.toInt_add x y)
  apply select _ _ _ lo hi (BitVec.toInt_add x y)

  -- Only the most significant bit (msb) survives the final shift.
  -- Distribute it over the bit operations, then express each input
  -- sign as an integer inequality so the wrap cases settle the mask.
  rw [addMask, sign]
  have neg (v : Word) : v.toInt < 0 ↔ v.msb = true := by simp [BitVec.msb_eq_toInt]
  simp only [neg]
  simp only [BitVec.msb_and, BitVec.msb_xor, Bool.and_eq_true, differs]
  simp only [BitVec.msb_eq_toInt, decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

/-- The XOR correction implements signed saturating addition. -/
theorem add_xor (x y : Word) :
    (xor (x + y) (addMask x y (x + y))).toInt = clamp (x.toInt + y.toInt) :=
  (addition x y).1

/-- The complementary masks give the same sum for every input pair. -/
theorem add_blend (x y : Word) :
    (blend (x + y) (addMask x y (x + y))).toInt = clamp (x.toInt + y.toInt) :=
  (addition x y).2

/-- AArch64 and x86 can use the signed overflow flag from ADD.
On overflow the sign of the wrapped sum selects the correct limit. -/
theorem add_overflow (x y : Word) :
    (if x.saddOverflow y then endpoint (x + y) else x + y).toInt = clamp (x.toInt + y.toInt) := by
  -- Two signed words add to at most a signed 33-bit value, so the
  -- low word wraps at most once. The flag rules out the unwrapped
  -- case exactly when the instruction selects a saturation limit.
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  have yl := BitVec.le_toInt y
  have yh := BitVec.toInt_lt (x := y)
  have zl := BitVec.le_toInt (x + y)
  have zh := BitVec.toInt_lt (x := x + y)
  have cases := wrap (x + y) _ (by omega) (by omega) (BitVec.toInt_add x y)
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, clamp]
  split
  · rw [correction]
    split <;> omega
  · omega

/-- For a signed 33-bit result q, shifting by 32 gives its sign mask.
Compare that mask with the replicated sign of the low 32 bits. In a
64-bit container the shifted value is just the high 32-bit word. -/
def narrowMask {n : Nat} (q : BitVec n) : Word :=
  (q.sshiftRight 32).setWidth 32 ^^^ (q.setWidth 32).sshiftRight 31

/-- Narrowing a word retains its signed value modulo 2^32. -/
theorem lowWord {n : Nat} (h : 32 ≤ n) (q : BitVec n) :
    (q.setWidth 32).toInt = q.toInt.bmod (2^32) := by
  rw [← BitVec.signExtend_eq_setWidth_of_le q h, BitVec.toInt_signExtend,
    Nat.min_eq_left h]

/-- The register can be wider than 33 bits, provided the signed
value fits in 33. In that range the mismatch mask selects the exact
clipped result for both correction expressions. -/
theorem narrow {n : Nat} (h : 32 ≤ n) (q : BitVec n)
    (lo : -(2^32) ≤ q.toInt) (hi : q.toInt < 2^32) :
    (xor (q.setWidth 32) (narrowMask q)).toInt = clamp q.toInt ∧
    (blend (q.setWidth 32) (narrowMask q)).toInt = clamp q.toInt := by
  -- No wrap leaves the two sign masks equal, so their XOR vanishes.
  -- Either wrap reverses the sign and makes their XOR all ones.
  have cases := wrap _ _ lo hi (lowWord h q)
  apply select _ _ _ lo hi (lowWord h q)
  have fill : (q.sshiftRight 32).setWidth 32 =
      if q.toInt < 0 then BitVec.allOnes 32 else 0#32 := by
    -- The bound on the value matters even in a wider container. For
    -- example, 2^32 shifted by 32 would give 1, an invalid mask.
    apply BitVec.eq_of_toInt_eq
    rw [lowWord h, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
      Int.bmod_eq_of_le (by omega) (by omega)]
    split
    · rw [BitVec.toInt_allOnes]
      omega
    · rw [BitVec.toInt_zero]
      omega
  rw [narrowMask, fill, sign]
  split <;> split <;> split <;> first | decide | omega

/-- Every signed 33-bit input satisfies the range required by the XOR
correction, including the smallest possible input, -2^32. -/
theorem narrow_xor (q : BitVec 33) :
    (xor (q.setWidth 32) (narrowMask q)).toInt = clamp q.toInt :=
  (narrow (by decide) q (BitVec.le_toInt q) BitVec.toInt_lt).1

/-- Complementary masks implement the same saturating conversion. -/
theorem narrow_blend (q : BitVec 33) :
    (blend (q.setWidth 32) (narrowMask q)).toInt = clamp q.toInt :=
  (narrow (by decide) q (BitVec.le_toInt q) BitVec.toInt_lt).2

/-- The byte encodes a multiplier of factor / 128. Since the largest
multiplier is less than two, even -2^31 times 255/128 exceeds -2^32.
Integer division by a positive divisor in Lean rounds down. -/
theorem scale_fits (x factor : Int) (xl : -(2^31) ≤ x) (xh : x < 2^31)
    (ll : 0 ≤ factor) (lh : factor ≤ 255) :
    -(2^32) ≤ x * factor / 128 ∧ x * factor / 128 < 2^32 := by
  -- Multiplication by a nonnegative factor preserves the two bounds.
  -- Each endpoint is constant, leaving linear inequalities in factor.
  have low := Int.mul_le_mul_of_nonneg_right xl ll
  have high := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt xh) ll
  omega

/-- The Rust expression widens the signed input and the unsigned
factor to i64 before multiplication. Shift by seven to divide by 128. -/
def scale (x : Word) (factor : BitVec 8) : BitVec 64 :=
  (x.signExtend 64 * BitVec.ofInt 64 factor.toNat).sshiftRight 7

private theorem wide (x : Word) :
    (x.signExtend 64).toInt = x.toInt := by
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  rw [BitVec.toInt_signExtend, Nat.min_eq_right (by decide : 32 ≤ 64),
    Int.bmod_eq_of_le (by omega) (by omega)]

/-- The Armv7-M candidate adds in 64 bits before narrowing. Signed
32-bit inputs make the sum fit in 33 bits, so the high word is the
sign mask used by the same clipping rule as fixed-point scaling. -/
theorem wide_add (x y : Word) :
    let q := x.signExtend 64 + y.signExtend 64
    (xor (q.setWidth 32) (narrowMask q)).toInt = clamp (x.toInt + y.toInt) := by
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  have yl := BitVec.le_toInt y
  have yh := BitVec.toInt_lt (x := y)
  let q := x.signExtend 64 + y.signExtend 64
  have value : q.toInt = x.toInt + y.toInt := by
    rw [BitVec.toInt_add, wide, wide, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [← value]
  exact (narrow (by decide) q (by omega) (by omega)).1

/-- The signed product fits in 64 bits. Shifting it by seven therefore
performs floor division on the exact product, including negative inputs. -/
theorem scaled (x : Word) (factor : BitVec 8) :
    (scale x factor).toInt = x.toInt * factor.toNat / 128 := by
  -- The full product has magnitude at most 2^31 * 255. Consequently
  -- both conversions and the product in 64 bits preserve exact values.
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  have ll : 0 ≤ (factor.toNat : Int) := by omega
  have lh := factor.isLt
  have low := Int.mul_le_mul_of_nonneg_right xl ll
  have high := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt xh) ll
  rw [scale, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    BitVec.toInt_mul, wide, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (n := (factor.toNat : Int)) (by omega) (by omega),
    Int.bmod_eq_of_le (by omega) (by omega)]
  rfl

private theorem scaled_narrow (x : Word) (factor : BitVec 8) :
    (xor ((scale x factor).setWidth 32) (narrowMask (scale x factor))).toInt =
      clamp (x.toInt * factor.toNat / 128) ∧
    (blend ((scale x factor).setWidth 32) (narrowMask (scale x factor))).toInt =
      clamp (x.toInt * factor.toNat / 128) := by
  -- The scaled value fits in 33 bits, so the high half of this
  -- 64-bit result can serve as a sign mask.
  have lh := factor.isLt
  have fits := scale_fits x.toInt factor.toNat (BitVec.le_toInt x)
    BitVec.toInt_lt (by omega) (by omega)
  rw [← scaled x factor] at fits ⊢
  exact narrow (by decide) _ fits.1 fits.2

/-- The XOR correction clips the scaled product after rounding down. -/
theorem scale_xor (x : Word) (factor : BitVec 8) :
    (xor ((scale x factor).setWidth 32) (narrowMask (scale x factor))).toInt =
      clamp (x.toInt * factor.toNat / 128) :=
  (scaled_narrow x factor).1

/-- Complementary masks clip the same scaled product. -/
theorem scale_blend (x : Word) (factor : BitVec 8) :
    (blend ((scale x factor).setWidth 32) (narrowMask (scale x factor))).toInt =
      clamp (x.toInt * factor.toNat / 128) :=
  (scaled_narrow x factor).2

/-- Avoid a wide multiplication by splitting x into a signed high
part and an unsigned low byte. In x = 256 * high + low, only the low
product can contribute a fractional part after division by 128.
Widen the high product before doubling it, since it can exceed i32
after that step. -/
def scaleSplit (x : Word) (factor : BitVec 8) : BitVec 64 :=
  let c := BitVec.ofInt 32 factor.toNat
  let high := x.sshiftRight 8 * c
  let low := (x &&& 255#32) * c
  2#64 * high.signExtend 64 + (low.sshiftRight 7).signExtend 64

/-- Masking selects the Euclidean remainder in 0..255 even for
negative x. Unsigned and signed interpretations differ by a multiple
of 2^32, itself divisible by 256. -/
private theorem low_byte (x : Word) :
    (x &&& 255#32).toInt = x.toInt % 256 := by
  have h : (255#32).toNat = 2^8 - 1 := by decide
  rw [BitVec.toInt_and, h, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod,
    Int.bmod_eq_of_le (by omega) (by omega)]
  unfold BitVec.toInt
  split <;> omega

/-- Multiply the Euclidean division identity by factor. Dividing the
high product's factor of 256 by 128 gives exactly two. The remaining
term may be rounded independently because the first term is integral. -/
private theorem split_identity (x factor : Int) :
    2 * ((x / 256) * factor) + ((x % 256) * factor) / 128 = x * factor / 128 := by
  have h : (x % 256) * factor + 256 * ((x / 256) * factor) = x * factor := by
    rw [← Int.mul_assoc, ← Int.add_mul, Int.emod_add_mul_ediv]
  omega

/-- Two 32-bit multiplications reproduce the entire 64-bit quotient.
The same high and low halves therefore drive both saturation rules. -/
theorem split_exact (x : Word) (factor : BitVec 8) : scaleSplit x factor = scale x factor := by
  -- The signed high part has magnitude at most 2^23. Multiplying by
  -- 255 gives less than 2^31. The low product is at most 255 * 255.
  have xl := BitVec.le_toInt x
  have xh := BitVec.toInt_lt (x := x)
  have ll : 0 ≤ (factor.toNat : Int) := by omega
  have lh := factor.isLt
  have lo := Int.mul_le_mul_of_nonneg_right (show -(2^23) ≤ x.toInt / 256 by omega) ll
  have hi := Int.mul_le_mul_of_nonneg_right (show x.toInt / 256 ≤ 2^23 by omega) ll
  have hi' := Int.mul_le_mul_of_nonneg_right (show x.toInt % 256 ≤ 255 by omega) ll
  have lo' := Int.mul_le_mul_of_nonneg_right (show 0 ≤ x.toInt % 256 by omega) ll

  -- Express shifts as floor division and replace the low byte with
  -- the corresponding remainder. Each reduction below is the identity
  -- because its input fits in the width of the operation.
  apply BitVec.eq_of_toInt_eq
  unfold scaleSplit
  dsimp only
  rw [BitVec.toInt_add, BitVec.toInt_mul, show (2#64).toInt = 2 by decide,
    wide, wide, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    BitVec.toInt_mul, BitVec.toInt_mul, BitVec.toInt_ofInt, low_byte,
    BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    Int.bmod_eq_of_le (n := (factor.toNat : Int)) (by omega) (by omega),
    show ((2^8 : Nat) : Int) = 256 by decide,
    Int.bmod_eq_of_le (n := x.toInt / 256 * factor.toNat) (by omega) (by omega),
    Int.bmod_eq_of_le (n := x.toInt % 256 * factor.toNat) (by omega) (by omega),
    Int.bmod_eq_of_le (n := 2 * (x.toInt / 256 * factor.toNat)) (by omega) (by omega),
    Int.bmod_eq_of_le (by omega) (by omega), scaled]
  exact split_identity _ _

/-- The split product with XOR preserves the result for every factor. -/
theorem split_xor (x : Word) (factor : BitVec 8) :
    (xor ((scaleSplit x factor).setWidth 32) (narrowMask (scaleSplit x factor))).toInt =
      clamp (x.toInt * factor.toNat / 128) := by
  rw [split_exact, scale_xor]

/-- The same product works with complementary masks. -/
theorem split_blend (x : Word) (factor : BitVec 8) :
    (blend ((scaleSplit x factor).setWidth 32) (narrowMask (scaleSplit x factor))).toInt =
      clamp (x.toInt * factor.toNat / 128) := by
  rw [split_exact, scale_blend]

end Superoptimize.Saturation
