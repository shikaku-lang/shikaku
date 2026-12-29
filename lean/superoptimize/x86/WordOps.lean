import Abs
import Probe

/-!
# Which register receives the sign mask?

In both x86 probes the byte following a register opcode selects its
operands. For example, C1 F8 1F shifts EAX arithmetically by 31.
Changing F8 to F9 writes ECX instead. Read the bytes in increasing
address order, starting at an instruction boundary.

Use the Intel 64 and IA-32 Architectures Software Developer's Manual,
volume 2, chapter 2 (ModR/M), and the MOV, NEG, AND, SAR, XOR, and
RET entries. These unprefixed forms operate on 32-bit words in both
modes. Assume normal execution up to the final RET. Observe only EAX,
leaving flags, high register halves, return control flow, and timing
outside the claim.
-/

set_option autoImplicit false

namespace Superoptimize.X86
open Abs (Word)

/-- Only the low eight register numbers are encodable here. A write
updates the low word that subsequent 32-bit operands will read. -/
abbrev Regs := Nat → Word

def put (r : Regs) (d : Nat) (x : Word) : Regs :=
  fun i => if i = d then x else r i

/-- Accept a register-only sequence ending in a single RET. In
ModR/M the top two bits must be 11, the middle three select a source
or an opcode extension, and the low three select the destination. -/
def run : List UInt8 → Regs → Option Int
  | [0xc3], r => some (r 0).toInt
  | 0xc1 :: m :: count :: rest, r => do
    -- SAR uses extension 7, so all five high bits are set. A 32-bit
    -- operand uses only the low five bits of the immediate count.
    guard (m.toNat / 8 == 31)
    let d := m.toNat % 8
    run rest (put r d ((r d).sshiftRight (count.toNat % 32)))
  | op :: m :: rest, r => do
    guard (m.toNat / 64 == 3)
    let s := m.toNat / 8 % 8
    let d := m.toNat % 8

    -- MOV copies a source. AND and XOR also read the old destination.
    -- NEG uses extension 3 and wraps modulo 2^32, including at MIN.
    let x ← match op with
      | 0x89 => some (r s)
      | 0x21 => some (r d &&& r s)
      | 0x31 => some (r d ^^^ r s)
      | 0xf7 => if s = 3 then some (-(r d)) else none
      | _ => none
    run rest (put r d x)
  | _, _ => none

end Superoptimize.X86
