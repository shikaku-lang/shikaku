import Source
import arm.Product
import aarch64.Product
import thumbv6m.Product
import thumbv7m.Product
import thumbv7em.Product
import x86.Product
import x86_64.Product
import riscv.Product
import pi32v2.Product
import riscv.ProductLoop
import arm.Subtract
import aarch64.Subtract
import thumbv6m.Subtract
import thumbv7m.Subtract
import thumbv7em.Subtract
import x86.Subtract
import x86_64.Subtract
import riscv.Subtract
import pi32v2.Subtract
import arm.Negate
import arm.Add
import arm.Scale
import aarch64.Negate
import aarch64.Add
import aarch64.Scale
import thumbv6m.Negate
import thumbv6m.Add
import thumbv6m.Scale
import thumbv7m.Negate
import thumbv7m.Add
import thumbv7m.Scale
import thumbv7em.Negate
import thumbv7em.Add
import thumbv7em.Scale
import x86.Negate
import x86.Add
import x86.Scale
import x86_64.Negate
import x86_64.Add
import x86_64.Scale
import riscv.Negate
import riscv.Add
import riscv.Scale
import riscv.ScaleByte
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

/-- Register all operations together. A target cannot enter the
matrix without a return-value proof for each measured function. -/
private structure Profile where
  target : String
  negate : Probe
  add : Probe
  scale : Probe
  subtract : Probe
  product15 : Probe
  product31 : Probe

private def profiles : List Profile :=
  [⟨"armv7a-none-eabi",
     Arm.negateProbe, Arm.addProbe, Arm.scaleProbe, Arm.subtractProbe,
     Arm.product15Probe, Arm.product31Probe⟩,
   ⟨"aarch64-unknown-none",
     AArch64.negateProbe, AArch64.addProbe, AArch64.scaleProbe, AArch64.subtractProbe,
     AArch64.product15Probe, AArch64.product31Probe⟩,
   ⟨"thumbv6m-none-eabi",
     Thumbv6m.negateProbe, Thumbv6m.addProbe, Thumbv6m.scaleProbe, Thumbv6m.subtractProbe,
     Thumbv6m.product15Probe, Thumbv6m.product31Probe⟩,
   ⟨"thumbv7m-none-eabi",
     Thumbv7m.negateProbe, Thumbv7m.addProbe, Thumbv7m.scaleProbe, Thumbv7m.subtractProbe,
     Thumbv7m.product15Probe, Thumbv7m.product31Probe⟩,
   ⟨"thumbv7em-none-eabihf",
     Thumbv7em.negateProbe, Thumbv7em.addProbe, Thumbv7em.scaleProbe, Thumbv7em.subtractProbe,
     Thumbv7em.product15Probe, Thumbv7em.product31Probe⟩,
   ⟨"i686-unknown-linux-gnu",
     X86.negateProbe, X86.addProbe, X86.scaleProbe, X86.subtractProbe,
     X86.product15Probe, X86.product31Probe⟩,
   ⟨"x86_64-unknown-linux-gnu",
     X86_64.negateProbe, X86_64.addProbe, X86_64.scaleProbe, X86_64.subtractProbe,
     X86_64.product15Probe, X86_64.product31Probe⟩,
   ⟨"riscv32i-unknown-none-elf",
     RiscV.rv32iProbe, RiscV.rv32iAddProbe, RiscV.rv32iScaleProbe, RiscV.rv32iSubtractProbe,
     RiscV.rv32iProduct15Probe, RiscV.rv32iProduct31Probe⟩,
   ⟨"riscv32imac-unknown-none-elf",
     RiscV.rv32imacProbe, RiscV.rv32imacAddProbe, RiscV.rv32imacScaleProbe, RiscV.rv32imacSubtractProbe,
     RiscV.rv32imacProduct15Probe, RiscV.rv32imacProduct31Probe⟩,
   ⟨"riscv64gc-unknown-none-elf",
     RiscV.rv64gcProbe, RiscV.rv64gcAddProbe, RiscV.rv64gcScaleProbe, RiscV.rv64gcSubtractProbe,
     RiscV.rv64gcProduct15Probe, RiscV.rv64gcProduct31Probe⟩,
   ⟨"pi32v2-unknown-none",
     Schedule.negateProbe, Schedule.addProbe, Schedule.scaleProbe, Schedule.subtractProbe,
     Schedule.product15Probe, Schedule.product31Probe⟩]

private def probes : List Probe :=
  -- Both of these shorter subtraction paths observe overflow. Keep
  -- their certificates separate from the fixed-trace probes.
  [RiscV.rv32imacSubtractSizeProbe, Schedule.subtractSizeProbe] ++
    profiles.flatMap fun p => [p.negate, p.add, p.scale, p.subtract, p.product15, p.product31]

private def load (probe : Probe) : IO ((source : String) × CompiledPattern source) := do
  let source ← IO.FS.readFile ("../../superoptimize/" ++ probe.name ++ ".shk")
  match compilePattern source with
  | .error msg => throw <| IO.userError s!"{probe.name}: {msg}"
  | .ok pattern => return ⟨source, pattern⟩

/-- An opcode mismatch, a denied operand, and a resource error all
stop the check. Only a positive decision can use the reviewed image. -/
private def check {source : String} (probe : Probe) (p : CompiledPattern source)
    (bytes : List UInt8) : IO Unit := do
  let .isTrue _ := probe.certify p bytes |
    throw <| IO.userError s!"{probe.name} failed its pattern or differs from the proved code"

/-- Changing a fixed opcode bit must prevent recognition. Changing a
captured operand can leave the format intact but must fail a requirement.
A resource failure would say nothing about either case. -/
private def exercise (probe : Probe) : IO Unit := do
  let ⟨_, pattern⟩ ← load probe
  let bytes := probe.code
  check probe pattern bytes
  -- Run the source independently once per image. The agreement theorem
  -- covers every input, including the negative cases below.
  let .ok true := pattern.entry.eval ({} : FiniteFacts).total [bytes] |
    throw <| IO.userError s!"{probe.name} failed reference evaluation"
  let p := pattern.vm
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
  IO.FS.writeBinFile (dir / "pattern.shkc") ⟨pattern.program.toArray⟩
  IO.FS.writeBinFile (dir / "body.bin") ⟨bytes.toArray⟩
  IO.FS.writeBinFile (dir / "recognition.bin") masks
  IO.println s!"{probe.name}: checked {bytes.length} bytes and {8 * bytes.length} single-bit changes"

/-- Both functions occupy 16 bytes. The add pattern accepts the sum,
but the negation proof cannot justify those bytes. Conversely, the
negation bytes have the right value proof but fail the add pattern. -/
private def checkMismatches : IO Unit := do
  let ⟨_, add⟩ ← load Arm.addProbe
  let negate := AArch64.negateProbe
  let .isFalse _ := negate.certify add Arm.addProbe.code |
    throw <| IO.userError "a matching pattern bypassed the exact byte check"
  let .isFalse _ := negate.certify add negate.code |
    throw <| IO.userError "the exact bytes bypassed the pattern check"

private def checkFile (probe : Probe) (path : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let ⟨_, p⟩ ← load probe
  check probe p bytes
  IO.println s!"{probe.name}: matched all {bytes.length} bytes"

def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    probes.forM exercise
    checkMismatches
    IO.FS.writeFile ".lake/images/manifest" (String.intercalate "\n" (probes.map Probe.name))
  | ["--targets"] =>
    for p in profiles do
      IO.println s!"{p.target} {p.negate.name}"
  | ["--synthesis", directory] =>
    -- Recreate the obligations independently, then require the solver's
    -- binary witnesses to pass the same checks as rustc's output.
    Replay.checkFiles directory
    let dir : System.FilePath := directory
    checkFile Schedule.addProbe (dir / "add.bin")
    checkFile Schedule.subtractProbe (dir / "subtract.bin")
  | ["--target", target, directory] =>
    let some p := profiles.find? (·.target == target)
      | throw <| IO.userError s!"unknown target {target}"
    let dir : System.FilePath := directory
    checkFile p.negate (dir / "negate_ct.bin")
    checkFile p.add (dir / "add_ct.bin")
    checkFile p.scale (dir / "scale_ct.bin")
    checkFile p.subtract (dir / "subtract_ct.bin")
    if target == "riscv32imac-unknown-none-elf" then
      checkFile RiscV.rv32imacSubtractSizeProbe (dir / "difference_public_size.bin")
    if target == "pi32v2-unknown-none" then
      checkFile Schedule.subtractSizeProbe (dir / "difference_public_size.bin")
    checkFile p.product15 (dir / "product15_ct.bin")
    checkFile p.product31 (dir / "product31_ct.bin")
  | [name, path] =>
    let some probe := probes.find? (·.name == name)
      | throw <| IO.userError s!"unknown probe {name}"
    checkFile probe path
  | _ => throw <| IO.userError "expected --targets, --synthesis DIR, --target TRIPLE DIR, or NAME FILE"
