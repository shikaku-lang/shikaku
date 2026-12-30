import Abs
import Probe
import Saturation
import Pi32v2
import pi32v2.Window

/-!
# What value do the straight-line pi32v2 probes return?

For example, adding one to 0x7fffffff wraps to 0x80000000 in r2. The
add probe must still return 0x7fffffff in r0. Follow the disassembly
one register write at a time, using the previous binding on the right
of each assignment. Both arguments arrive in r0 and r1.

The decoder below covers only the forms in the measured images.
It uses pi32v2-lean for scalar shifts. The other instructions assume
the word operations shown in the disassembly. Assume straight-line
execution from entry to return. Observe only the result in r0, leaving
flags, instruction fetch, control flow at return, and timing outside
the claim.
-/

set_option autoImplicit false

namespace Superoptimize.Schedule
open Saturation (Word clamp)

/-- The 22-byte add probe (`add_ct`) adds two signed integers. -/
def add (r0 r1 : Word) : Word :=
  -- Keep the wrapped sum in r2. The top bit of r0 after AND says
  -- whether the sign of the sum differs from both input signs.
  let r2 := r1 + r0
  let r0 := r0 ^^^ r2
  let r1 := r1 ^^^ r2
  let r0 := r0 &&& r1

  -- On overflow a negative r2 needs MAX, a nonnegative one MIN.
  -- Flipping bit 31 of the replicated sign selects that limit.
  -- XOR with the wrapped sum gives the bits to flip. Apply them
  -- only when r0 broadcasts an overflow to all 32 positions.
  let r1 := r2.sshiftRight 31
  let r1 := r1 ^^^ r2
  let r1 := r1 ^^^ 0x80000000#32
  let r0 := r0.sshiftRight 31
  let r0 := r0 &&& r1
  let r0 := r0 ^^^ r2
  r0

/-- The returned word clips the exact integer sum at the signed limits. -/
theorem add_correct (x y : Word) :
    (add x y).toInt = clamp (x.toInt + y.toInt) := by
  -- Evaluating the recovered witness and its correction reduces to
  -- the same register writes as add, so its proof applies directly.
  exact Window.sum x y

/-- The 26-byte scale probe (`scale_ct`) takes the unsigned low byte
of r1 in units of 1/128. The other 24 incoming bits are arbitrary. -/
def scale (r0 r1 : Word) : Word :=
  -- The first instruction clears the upper bits before the signed
  -- multiply. Shift the entire product in r1_r0 to round down even
  -- for negative fractions. The last two bindings read the two
  -- halves of that pair without executing further instructions.
  let r1 := (r1.setWidth 8).setWidth 32
  let pair := r1.signExtend 64 * r0.signExtend 64
  let pair := pair.sshiftRight 7
  let r0 := pair.setWidth 32
  let r1 := (pair.sshiftRight 32).setWidth 32

  -- The quotient fits in 33 signed bits. Its upper word differs from
  -- the sign extension of r0 exactly on overflow. Save that mask in
  -- r3 before reusing r2 for the bits to flip.
  let r2 := r0.sshiftRight 31
  let r3 := r2 ^^^ r1
  let r2 := r2 ^^^ r0
  let r2 := r2 ^^^ 0x80000000#32
  let r2 := r2 &&& r3
  let r0 := r0 ^^^ r2
  r0

/-- An unsigned byte fits in a nonnegative signed 32-bit word,
so sign extension for the multiply preserves its unsigned value. -/
private theorem factor_unsigned (factor : BitVec 8) :
    (factor.setWidth 32).signExtend 64 = BitVec.ofInt 64 factor.toNat := by
  have fits := BitVec.toNat_setWidth_of_le (b := factor) (by decide : 8 ≤ 32)
  have small : 2 * (factor.setWidth 32).toNat < 2^32 := by
    have := factor.isLt
    omega
  rw [BitVec.signExtend, BitVec.toInt_eq_toNat_of_lt small, fits]

/-- Divide the exact product by 128, rounding down, then saturate. -/
theorem scale_correct (x y : Word) :
    (scale x y).toInt = clamp (x.toInt * (y.setWidth 8).toNat / 128) := by
  -- Align the signed product with the widened product in the proof
  -- of scale_xor. The high half of q then supplies the overflow test.
  unfold scale
  dsimp only
  rw [factor_unsigned, BitVec.mul_comm, ← Saturation.scale]
  let q := Saturation.scale x (y.setWidth 8)
  let sign := (q.setWidth 32).sshiftRight 31

  -- The probe XORs the high word into the sign mask and ANDs the
  -- mask into the correction. Both operand orders are interchangeable.
  rw [BitVec.xor_comm sign ((q.sshiftRight 32).setWidth 32),
      BitVec.xor_comm sign (q.setWidth 32), BitVec.and_comm]
  exact Saturation.scale_xor x (y.setWidth 8)

/-- Exact bodies of the isolated probes in memory order. The independent
Shikaku patterns [add](../../../superoptimize/pi32v2/add.shk) and [scale](../../../superoptimize/pi32v2/scale.shk) read these bytes. -/
def addCode : List UInt8 :=
  [0x12, 0x1c, 0x28, 0x19, 0x29, 0x19, 0x90, 0x19, 0xa9, 0xbf, 0x29, 0x19,
   0x39, 0x3f, 0x88, 0xbf, 0x90, 0x19, 0x28, 0x19, 0x80, 0x00]

/-- The reviewed add image is exactly the encoded SAT witness between
the wrapping addition and the fixed correction. Swapping independent
XORs would give the same value but a different image. -/
theorem addCode_eq_window : addCode = Replay.image false := by rfl

def scaleCode : List UInt8 :=
  [0x11, 0x17, 0xf8, 0xe1, 0x10, 0x10, 0xd0, 0xe1, 0x07, 0x0c, 0x8a, 0xbf,
   0x90, 0xe1, 0x21, 0x31, 0x0a, 0x19, 0x3a, 0x3f, 0xb2, 0x19, 0x28, 0x19,
   0x80, 0x00]

private abbrev Regs := Pi32v2.Reg → Word

private def put (r : Regs) (dst : Pi32v2.Reg) (x : Word) : Regs :=
  fun i => if i = dst then x else r i

/-- Read from an instruction boundary. Treat the adjacent long multiply
and pair shift as one operation because the intermediate register pair
is never read elsewhere. Keep both halves until the shift is complete.
Only a final RTS can return a value. -/
def result : List UInt8 → Regs → Option Int
  | [0x80, 0x00], r => some (r 0).toInt
  | 0xa1 :: 0xe0 :: 0 :: 0 :: rest, r => result rest (put r 1 (0 - r 0))
  | 0xf8 :: 0xe1 :: 0x10 :: 0x10 :: 0xd0 :: 0xe1 :: a :: b :: rest, r => do
    -- The pair shift splits its count across two bytes. Restrict the
    -- decoder to the three immediates used by the measured products.
    guard ((a = 7 ∧ b = 12) ∨ (a = 15 ∧ (b = 12 ∨ b = 13)))
    let n := a.toNat + 16 * (b.toNat % 2)
    let q := ((r 1).signExtend 64 * (r 0).signExtend 64).sshiftRight n
    result rest (put (put r 0 (q.setWidth 32)) 1 ((q.sshiftRight 32).setWidth 32))
  | 0x90 :: 0xe1 :: 0x21 :: 0x31 :: rest, r => result rest (put r 3 (r 2 ^^^ r 1))
  | lo :: hi :: rest, r => do
    -- Two-address forms read the destination before overwriting it.
    -- For an ASR, obtain both registers and the effective count from
    -- the ISA model. Any other halfword fails to decode.
    let next ← match lo, hi with
      | 0x11, 0x17 => some (put r 1 (((r 1).setWidth 8).setWidth 32))
      | 0x99, 0x17 => some (put r 1 (((r 1).setWidth 16).signExtend 32))
      | 0x12, 0x1c => some (put r 2 (r 1 + r 0))
      | 0x0a, 0x1e => some (put r 2 (r 0 - r 1))
      | 0x09, 0x19 => some (put r 1 (r 1 ^^^ r 0))
      | 0x18, 0x19 => some (put r 0 (r 0 ^^^ r 1))
      | 0x28, 0x19 => some (put r 0 (r 0 ^^^ r 2))
      | 0x29, 0x19 => some (put r 1 (r 1 ^^^ r 2))
      | 0x0a, 0x19 => some (put r 2 (r 2 ^^^ r 0))
      | 0x90, 0x19 => some (put r 0 (r 0 &&& r 1))
      | 0xb2, 0x19 => some (put r 2 (r 2 &&& r 3))
      | 0x39, 0x3f => some (put r 1 (r 1 ^^^ 0x80000000#32))
      | 0x3a, 0x3f => some (put r 2 (r 2 ^^^ 0x80000000#32))
      | _, _ => do
        let i ← Pi32v2.decode lo.toBitVec hi.toBitVec
        pure (put r i.dest ((r i.source).sshiftRight i.amount))
    result rest next
  | _, _ => none

/-- Reducing the decoder on these bytes recovers exactly the register
schedule above, independently of all incoming scratch registers. -/
theorem add_image (r : Regs) :
    result addCode r = some (clamp ((r 0).toInt + (r 1).toInt)) := by
  change some (add (r 0) (r 1)).toInt = _
  exact congrArg some (add_correct _ _)

theorem scale_image (r : Regs) :
    result scaleCode r = some (clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)) := by
  change some (scale (r 0) (r 1)).toInt = _
  exact congrArg some (scale_correct _ _)

/-- The [negation probe](../../../superoptimize/pi32v2/negate.shk)
leaves the wrapping opposite in r1 while it builds the mask in r0.
Its final two-address XOR reads those words in reverse order. -/
def negateCode : List UInt8 :=
  [0xa1, 0xe0, 0, 0, 0x90, 0x19, 0x88, 0xbf, 0x18, 0x19, 0x80, 0]

theorem negate_image (r : Regs) :
    result negateCode r = some (Neg.specification (r 0)) := by
  let x := r 0
  change some (((x &&& (0 - x)).sshiftRight 31) ^^^ (0 - x)).toInt = _
  rw [BitVec.xor_comm]
  simpa using congrArg some (Neg.xor_correct x)

def negateProbe : Probe where
  name := "pi32v2/negate"
  code := negateCode
  Regs := Regs
  result := result
  expected := fun r => Neg.specification (r 0)
  correct := negate_image

def addProbe : Probe where
  name := "pi32v2/add"
  code := addCode
  Regs := Regs
  result := result
  expected := fun r => clamp ((r 0).toInt + (r 1).toInt)
  correct := add_image

def scaleProbe : Probe where
  name := "pi32v2/scale"
  code := scaleCode
  Regs := Regs
  result := result
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)
  correct := scale_image

end Superoptimize.Schedule
