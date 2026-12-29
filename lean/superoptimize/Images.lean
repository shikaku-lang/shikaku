import Shikaku.ByteFrontend
import arm.Negate
import aarch64.Negate
import thumbv6m.Negate
import thumbv7m.Negate
import thumbv7m.Mix
import thumbv7em.Negate
import x86.Negate
import x86_64.Negate
import riscv.Negate
import pi32v2.Arithmetic

/-!
# Do the bytes in a probe still match the reviewed function?

An ASR by 30 can look much like one by 31. Give the entire function
to a Shikaku bit pattern, including its return. Also compare the bytes
with the exact input to the Lean value theorem. A different instruction
selection needs review even if it happens to pass the pattern.

Run from lean/superoptimize/. With no arguments, exercise each recorded
image and all its one-bit mutations, then save the cases for the Rust
VM under .lake/images/. With a probe name and a file, check
the isolated machine code from a compiler invocation.
-/

set_option autoImplicit false

open Shikaku Superoptimize

/-- Associate each measured Rust target with its expected code before
reading the object. CI uses the same list to rebuild the standard targets.
Each registration includes a proof, even when two targets share a decoder. -/
private def negations : List (String × Probe) :=
  [
    ("armv7a-none-eabi", Arm.negateProbe),
    ("aarch64-unknown-none", AArch64.negateProbe),
    ("thumbv6m-none-eabi", Thumbv6m.negateProbe),
    ("thumbv7m-none-eabi", Thumbv7m.negateProbe),
    ("thumbv7em-none-eabihf", Thumbv7em.negateProbe),
    ("i686-unknown-linux-gnu", X86.negateProbe),
    ("x86_64-unknown-linux-gnu", X86_64.negateProbe),
    ("riscv32i-unknown-none-elf", RiscV.rv32iProbe),
    ("riscv32imac-unknown-none-elf", RiscV.rv32imacProbe),
    ("riscv64gc-unknown-none-elf", RiscV.rv64gcProbe),
    ("pi32v2-unknown-none", Schedule.negateProbe)]

private def probes : List Probe :=
  negations.map Prod.snd ++ [Thumbv7m.mixProbe, Schedule.gainProbe, Schedule.mixProbe]

private def load (probe : Probe) : IO (Pattern.Validated × ByteArray) := do
  let source ← IO.FS.readFile ("../../superoptimize/" ++ probe.name ++ ".shk")
  let bytes ← match compileProgram source with
    | .error msg => throw <| IO.userError msg
    | .ok bytes => pure bytes
  let some p := Pattern.validate bytes
    | throw <| IO.userError s!"{probe.name} did not compile to a valid binary pattern"
  return (p, ⟨bytes.toArray⟩)

/-- An opcode mismatch, a denied operand, and a resource error all
stop the check. Only a positive decision can use the reviewed image. -/
private def check (probe : Probe) (p : Pattern.Validated) (bytes : List UInt8) : IO Unit := do
  unless probe.accepts p bytes do
    throw <| IO.userError s!"{probe.name} failed its pattern or differs from the proved code"

/-- Changing a fixed opcode bit must prevent recognition. Changing a
captured operand can leave the format intact but must fail a requirement.
A resource failure would say nothing about either case. -/
private def exercise (probe : Probe) : IO Unit := do
  let (p, program) ← load probe
  let bytes := probe.code
  check probe p bytes
  let run := fun xs => p.evaluate {} [xs] p.steps p.pairs p.reads
  let .error .lengthMismatch := run (bytes.drop 1)
    | throw <| IO.userError s!"{probe.name} missed a truncation"
  let .error .lengthMismatch := run (bytes ++ [0])
    | throw <| IO.userError s!"{probe.name} missed a trailing byte"
  -- Record one mask byte per machine-code byte. Each set bit
  -- distinguishes a recognition error from a policy returning false.
  let mut masks := ByteArray.empty
  for i in [:bytes.length] do
    let mut mask : UInt8 := 0
    for bit in [:8] do
      let flag : UInt8 := 1 <<< UInt8.ofNat bit
      let changed := bytes.set i (bytes[i]! ^^^ flag)
      match run changed with
      | .error .recognition => mask := mask ||| flag
      | .ok false => pure ()
      | _ => throw <| IO.userError s!"{probe.name} failed at byte {i}, bit {bit}"
    masks := masks.push mask
  let dir : System.FilePath := ".lake/images" / probe.name
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "pattern.shkc") program
  IO.FS.writeBinFile (dir / "body.bin") ⟨bytes.toArray⟩
  IO.FS.writeBinFile (dir / "recognition.bin") masks
  IO.println s!"{probe.name}: checked {bytes.length} bytes and {8 * bytes.length} single-bit changes"

def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    probes.forM exercise
    IO.FS.writeFile ".lake/images/manifest" (String.intercalate "\n" (probes.map Probe.name))
  | ["--targets"] =>
    for (target, probe) in negations do
      IO.println s!"{target} {probe.name}"
  | [name, path] =>
    let some probe := probes.find? (·.name == name)
      | throw <| IO.userError s!"unknown probe {name}"
    let bytes := (← IO.FS.readBinFile path).data.toList
    let (p, _) ← load probe
    check probe p bytes
    IO.println s!"{name}: matched all {bytes.length} bytes"
  | _ => throw <| IO.userError "expected --targets, or a probe name and its raw code file"
