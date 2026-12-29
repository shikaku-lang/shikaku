import Probe
import riscv.Add
import riscv.Halving

/-!
# Can RV32I scale by a fraction without calling a helper?

The [probe](../../../superoptimize/rv32i/scale.shk) has 61 instructions.
The compiler unrolls seven signed averages, then adds the contribution
of bit 7 with the same correction as saturating addition. Decode all the words,
including the interleaved shifts that prepare later masks.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Saturation (Word clamp)
open Halving (mask mean partialSum)


-- The first seven instructions load bits 0 and 1. Each of the
-- next four groups finishes an average and prepares another input.
-- Only bits 23..20 of SLLI change between groups. Its immediate
-- is 31 - n, hence the sequence of bytes d5, c5, b5, a5.
private def start : List UInt8 :=
  [0x13, 0x96, 0xf5, 0x01, 0x93, 0x56, 0x15, 0x40, 0x13, 0x97, 0xe5, 0x01,
   0x13, 0x56, 0xf6, 0x41, 0x13, 0x57, 0xf7, 0x41, 0x33, 0x76, 0xd6, 0x00,
   0x33, 0x77, 0xa7, 0x00]

private def stepBytes (imm : UInt8) : List UInt8 :=
  [0xb3, 0x76, 0xc7, 0x00, 0x33, 0x46, 0xc7, 0x00, 0x13, 0x97, imm, 0x01,
   0x13, 0x56, 0x16, 0x40, 0x13, 0x57, 0xf7, 0x41, 0x33, 0x86, 0xc6, 0x00,
   0x33, 0x77, 0xa7, 0x00]

-- The last two averages overlap with extracting bit 7. LLVM schedules
-- LUI just after AND in the clipping code. The addition probe puts it just before.
private def penultimate : List UInt8 :=
  [0x93, 0x96, 0x85, 0x01, 0xb3, 0x77, 0xc7, 0x00, 0x33, 0x46, 0xc7, 0x00,
   0x93, 0x95, 0x95, 0x01, 0x13, 0x56, 0x16, 0x40, 0x93, 0xd5, 0xf5, 0x41,
   0x33, 0x86, 0xc7, 0x00]

private def finish : List UInt8 :=
  [0xb3, 0xf5, 0xa5, 0x00, 0x33, 0xf7, 0xc5, 0x00, 0xb3, 0xc5, 0xc5, 0x00,
   0x93, 0xd5, 0x15, 0x40, 0x93, 0xd6, 0xf6, 0x41, 0xb3, 0x05, 0xb7, 0x00,
   0x33, 0xf5, 0xa6, 0x00]

private def clip : List UInt8 :=
  [0x33, 0x86, 0xa5, 0x00, 0x33, 0x45, 0xa6, 0x00, 0xb3, 0x45, 0xb6, 0x00,
   0x33, 0x75, 0xb5, 0x00, 0xb7, 0x05, 0x00, 0x80, 0x93, 0x56, 0xf6, 0x41,
   0xb3, 0x45, 0xb6, 0x00, 0xb3, 0xc5, 0xd5, 0x00, 0x13, 0x55, 0xf5, 0x41,
   0x33, 0x75, 0xb5, 0x00, 0x33, 0x45, 0xc5, 0x00, 0x67, 0x80, 0x00, 0x00]

def rv32iScaleCode : List UInt8 :=
  start ++ stepBytes 0xd5 ++ stepBytes 0xc5 ++ stepBytes 0xb5 ++ stepBytes 0xa5 ++ penultimate ++ finish ++ clip

/-- The ABI supplies the factor as a zero-extended byte in a1.
The result must be independent of every incoming scratch register. -/
structure ByteCall where
  regs : Regs 32
  factor : (regs 11).toNat < 256


private theorem clip_value (r : Regs 32) :
    run false clip r = some (clamp ((r 10).toInt + (r 11).toInt)) :=
  fullSum (r 10) (r 11)

/-- At a block boundary, keep the register writes in program order.
The values use the operands from just before each write. This lets
each proof reduce only a short sequence of decoded instructions. -/
private def set (r : Regs 32) (d : Nat) (v : Word) : Regs 32 :=
  fun i => if i = d ∧ d ≠ 0 then v else r i

private def penultimateRegs (r : Regs 32) : Regs 32 :=
  let y := r 11
  let a := r 12
  let b := r 14
  let c := mean b a
  let r := set r 13 (y <<< 24)
  let r := set r 15 (b &&& a)
  let r := set r 12 (b ^^^ a)
  let r := set r 11 (y <<< 25)
  let r := set r 12 ((b ^^^ a).sshiftRight 1)
  let r := set r 11 (mask y 6)
  set r 12 c

private theorem penultimate_ok (r : Regs 32) (rest : List UInt8) :
    run false (penultimate ++ rest) r = run false rest (penultimateRegs r) := by rfl

private def finishRegs (r : Regs 32) : Regs 32 :=
  let x := r 10
  let d := r 11 &&& x
  let c := r 12
  let top := (r 13).sshiftRight 31
  let r := set r 11 d
  let r := set r 14 (d &&& c)
  let r := set r 11 (d ^^^ c)
  let r := set r 11 ((d ^^^ c).sshiftRight 1)
  let r := set r 13 top
  let r := set r 11 (mean d c)
  set r 10 (top &&& x)

private theorem finish_ok (r : Regs 32) (rest : List UInt8) :
    run false (finish ++ rest) r = run false rest (finishRegs r) := by rfl

private def stepRegs (n : Nat) (r : Regs 32) : Regs 32 :=
  let a := r 12
  let b := r 14
  let r := set r 13 (b &&& a)
  let r := set r 12 (b ^^^ a)
  let r := set r 14 (r 11 <<< (31 - n))
  let r := set r 12 ((b ^^^ a).sshiftRight 1)
  let r := set r 14 (mask (r 11) n)
  let r := set r 12 (mean b a)
  set r 14 (mask (r 11) n &&& r 10)

private theorem step2_ok (r : Regs 32) (rest : List UInt8) :
    run false (stepBytes 0xd5 ++ rest) r = run false rest (stepRegs 2 r) := by rfl

private theorem step3_ok (r : Regs 32) (rest : List UInt8) :
    run false (stepBytes 0xc5 ++ rest) r = run false rest (stepRegs 3 r) := by rfl

private theorem step4_ok (r : Regs 32) (rest : List UInt8) :
    run false (stepBytes 0xb5 ++ rest) r = run false rest (stepRegs 4 r) := by rfl

private theorem step5_ok (r : Regs 32) (rest : List UInt8) :
    run false (stepBytes 0xa5 ++ rest) r = run false rest (stepRegs 5 r) := by rfl

private def startRegs (r : Regs 32) : Regs 32 :=
  let x := r 10
  let y := r 11
  let r := set r 12 (y <<< 31)
  let r := set r 13 (x.sshiftRight 1)
  let r := set r 14 (y <<< 30)
  let r := set r 12 (mask y 0)
  let r := set r 14 (mask y 1)
  let r := set r 12 (partialSum x y 0)
  set r 14 (mask y 1 &&& x)

private theorem start_ok (r : Regs 32) (rest : List UInt8) :
    run false (start ++ rest) r = run false rest (startRegs r) := by rfl

theorem rv32i_scale_correct (entry : ByteCall) :
    run false rv32iScaleCode entry.regs =
      some (clamp ((entry.regs 10).toInt * (entry.regs 11).toNat / 128)) := by
  -- At each boundary a2 carries the partial average and a4 the
  -- next selected word. The last two stages reuse the input registers.
  simp only [rv32iScaleCode, List.append_assoc]
  rw [start_ok, step2_ok, step3_ok, step4_ok, step5_ok, penultimate_ok, finish_ok, clip_value]
  let x := entry.regs 10
  let y := entry.regs 11
  change some (clamp ((mask y 7 &&& x).toInt + (partialSum x y 6).toInt)) = _
  rw [Halving.partialSum_eq, Int.add_comm]
  exact congrArg (fun z => some (clamp z)) (Halving.scaled x y entry.factor)

def rv32iScaleProbe : Probe where
  name := "rv32i/scale"
  code := rv32iScaleCode
  Regs := ByteCall
  result := fun bytes entry => run false bytes entry.regs
  expected := fun entry => clamp ((entry.regs 10).toInt * (entry.regs 11).toNat / 128)
  correct := rv32i_scale_correct

end Superoptimize.RiscV
