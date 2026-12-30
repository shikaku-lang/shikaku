import Arm

/-!
# Which Thumb-1 operations implement saturation?

These Armv6-M probes save r4, r6, r7, and lr, then set r7 to sp + 8.
The arithmetic can use r4 as a temporary. Restrict the decoder to r0
through r4, so the frame and return cannot influence the result. Assume
a valid stack and return address. The only flag read is the carry
passed directly from ADDS to ADCS.

The encodings below follow Arm DDI 0419, Thumb instruction details.
Each supported instruction occupies one little-endian halfword.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv6m
open Arm
open Saturation (Word)

/-- ADDS sets the carry when the unsigned sum reaches 2^32.
The quotient is zero or one because each addend is below 2^32. -/
def carry (u v : Word) : Word := BitVec.ofNat 32 ((u.toNat + v.toNat) / 2^32)

/-- Execute a Thumb instruction and preserve the carry only when
the next instruction can consume it in these probes. Reject ADCS
after anything other than a register ADDS. -/
private def step (w : Nat) (r : Regs) (flag : Option Word) :
    Option (Regs × Option Word) := do
  -- MOVS (immediate) encodes the destination above its eight-bit
  -- constant. All other supported instructions use the low bits.
  if w / 2048 = 4 then
    let d := w / 256 % 8
    guard (d ≤ 4)
    return (write r d (BitVec.ofNat 32 (w % 256)), none)

  let d := w % 8
  let m := w / 8 % 8
  guard (d ≤ 4 ∧ m ≤ 4)
  if w / 512 = 0x1800 / 512 then
    -- ADDS reads a third register from bits 8..6. Save the flag
    -- from the original operands even when d overwrites one.
    let n := w / 64 % 8
    guard (n ≤ 4)
    return (write r d (r m + r n), some (carry (r m) (r n)))
  if w / 512 = 0x1a00 / 512 then
    -- SUBS T1 takes the minuend from bits 5..3 and subtrahend
    -- from bits 8..6. No following instruction needs its flags.
    let n := w / 64 % 8
    guard (n ≤ 4)
    return (write r d (r m - r n), none)

  -- Immediate shifts put the count in bits 10..6. An encoded
  -- zero means 32 only for right shifts. The MOV form below
  -- accepts low registers only. UXTB keeps the least byte.
  let count := w / 64 % 32
  let right := if count = 0 then 32 else count
  let value ←
    if w / 2048 = 0 then some (r m <<< count)
    else if w / 2048 = 1 then some (r m >>> right)
    else if w / 2048 = 2 then some ((r m).sshiftRight right)
    else if w / 64 = 0x4600 / 64 then some (r m)
    else if w / 64 = 0xb2c0 / 64 then some (((r m).setWidth 8).setWidth 32)
    -- The remaining operations also read their destination.
    else if w / 64 = 0x4340 / 64 then some (r d * r m)
    else if w / 64 = 0x4040 / 64 then some (r d ^^^ r m)
    else if w / 64 = 0x4000 / 64 then some (r d &&& r m)
    else if w / 64 = 0x4140 / 64 then flag.map (fun c => r d + r m + c)
    else none
  return (write r d value, none)

/-- POP restores the frame and returns. No bytes may follow it. -/
private def execute : List UInt8 → Regs → Option Word → Option Int
  | [0xd0,0xbd], r, _ => some (r 0).toInt
  | lo :: hi :: rest, r, flag => do
    let (r, next) ← step (half lo hi) r flag
    execute rest r next
  | _, _, _ => none

/-- Require PUSH and ADD r7, sp, #8 before the arithmetic. -/
def framed (bytes : List UInt8) (r : Regs) : Option Int := do
  let 0xd0 :: 0xb5 :: 0x02 :: 0xaf :: rest := bytes | none
  execute rest r none

end Superoptimize.Thumbv6m
