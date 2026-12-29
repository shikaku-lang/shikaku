import Shikaku.ByteFrontend
import aarch64.Negate
import pi32v2.Arithmetic

/-!
# Do the bytes in a probe still match the reviewed function?

An ASR by 30 can look much like one by 31. Give the entire function
to a Shikaku bit pattern, including its return. Also compare the bytes
with the exact input to the Lean value theorem. A different instruction
selection needs review even if it happens to pass the pattern.

Run from lean/superoptimize/. With no arguments, exercise each recorded
image and all its one-bit mutations. With a probe name and a file, check
the isolated machine code from a compiler invocation.
-/

set_option autoImplicit false

open Shikaku Superoptimize

private def probes : List Probe :=
  [AArch64.negateProbe, Schedule.gainProbe, Schedule.mixProbe]

private def load (probe : Probe) : IO Pattern.Validated := do
  let source ← IO.FS.readFile ("../../superoptimize/" ++ probe.name ++ ".shk")
  let bytes ← match compileProgram source with
    | .error msg => throw <| IO.userError msg
    | .ok bytes => pure bytes
  let some p := Pattern.validate bytes
    | throw <| IO.userError s!"{probe.name} did not compile to a valid binary pattern"
  return p

/-- An opcode mismatch, a denied operand, and a resource error all
stop the check. Only a positive decision can use the reviewed image. -/
private def check (probe : Probe) (p : Pattern.Validated) (bytes : List UInt8) : IO Unit := do
  unless probe.accepts p bytes do
    throw <| IO.userError s!"{probe.name} failed its pattern or differs from the proved code"

/-- Changing a fixed opcode bit must prevent recognition. Changing a
captured operand can leave the format intact but must fail a requirement.
A resource failure would say nothing about either case. -/
private def exercise (probe : Probe) : IO Unit := do
  let p ← load probe
  let bytes := probe.code
  check probe p bytes
  let run := fun xs => p.evaluate {} [xs] p.steps p.pairs p.reads
  let .error .lengthMismatch := run (bytes.drop 1)
    | throw <| IO.userError s!"{probe.name} missed a truncation"
  let .error .lengthMismatch := run (bytes ++ [0])
    | throw <| IO.userError s!"{probe.name} missed a trailing byte"
  for i in [:bytes.length] do
    for bit in [:8] do
      let changed := bytes.set i (bytes[i]! ^^^ (1 <<< UInt8.ofNat bit))
      match run changed with
      | .error .recognition | .ok false => pure ()
      | _ => throw <| IO.userError s!"{probe.name} failed at byte {i}, bit {bit}"
  IO.println s!"{probe.name}: checked {bytes.length} bytes and {8 * bytes.length} single-bit changes"

def main (args : List String) : IO Unit := do
  match args with
  | [] => probes.forM exercise
  | [name, path] =>
    let some probe := probes.find? (·.name == name)
      | throw <| IO.userError s!"unknown probe {name}"
    let bytes := (← IO.FS.readBinFile path).data.toList
    check probe (← load probe) bytes
    IO.println s!"{name}: matched all {bytes.length} bytes"
  | _ => throw <| IO.userError "supply a probe name and its raw code file"
