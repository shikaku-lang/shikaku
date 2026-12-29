import Superoptimize
import Shikaku.ByteFrontend
import Shikaku.Bindings

/-!
# Replay the path from a named Shikaku rule to a Rust checker

Run from tests/superoptimize/ after building the modules. Fail on any
difference between the assembled trees and their compiled sources.
Compare the scalar Rust evaluator shipped in the crate and the binary
test fixture. The former uses decoded shifts. The latter receives only
the six machine-code bytes.
-/

open Pi32v2 Superoptimize

/-- Decode the two little-endian halfwords before offering the search
any facts. A bad tag or a broken register chain yields no replacement. -/
def replacePair (lo₁ hi₁ lo₂ hi₂ : Byte) : Option (Byte × Byte) := do
  let a ← decode lo₁ hi₁
  let b ← decode lo₂ hi₂
  return encode (← synthesize a b)

#guard replacePair 0x88 0xaf 0x88 0xa8 == some (0x88, 0xb7)
#guard replacePair 0x88 0xbf 0x88 0xa1 == some (0x88, 0xa0)
#guard replacePair 0x8b 0xa1 0xbb 0xa1 == some (0x8b, 0xa2)
#guard replacePair 0x8b 0xbf 0xbb 0xa1 == some (0x8b, 0xa0)
#guard replacePair 0x8b 0xa0 0xbb 0xa0 == some (0x8b, 0xa0)

-- A different source, a second live destination, or a malformed opcode
-- cannot justify this rule. A shift by 31 loses the correct carry for 32.
#guard replacePair 0x8b 0xa1 0xab 0xa1 == none
#guard replacePair 0x8b 0xa1 0xbc 0xa1 == none
#guard replacePair 0x00 0xa1 0xbb 0xa1 == none
#guard !accepts ⟨3, 0, 31⟩ ⟨3, 3, 1⟩ ⟨3, 0, 31⟩

/-- Keep the command line in memory order. Each argument must name
exactly one byte. This also rules out truncating an oversized input. -/
private def readByte (hex : String) : IO Byte := do
  let some b := (List.range 256).find? (fun n => (BitVec.ofNat 8 n).toHex == hex.toLower)
    | throw <| IO.userError s!"expected two hexadecimal digits, got {hex}"
  return BitVec.ofNat 8 b

private def instruction (lo hi : String) : IO Asr := do
  let some i := decode (← readByte lo) (← readByte hi)
    | throw <| IO.userError "expected a 16-bit immediate ASR"
  return i

/-- Compile the binary pattern, checking its complete layout, instruction
stream, and budgets against the program used for the proof. -/
private def binaryPolicy (write : Bool) : IO Shikaku.Pattern.Validated := do
  let source ← IO.FS.readFile "../../examples/pi32v2-asr.shk"
  let code ← match Shikaku.compileProgram source with
    | .error msg => throw <| IO.userError msg
    | .ok code => pure code
  unless code == Shikaku.Pattern.encode Raw.program Raw.layouts do
    throw <| IO.userError "pi32v2-asr.shk differs from the binary rule"
  let some p := Shikaku.Pattern.validate code
    | throw <| IO.userError "invalid binary program"
  unless p.steps == 82 && p.peak == 13 && p.pairs == 0 && p.reads == 18 do
    throw <| IO.userError "unexpected binary rule costs"
  let path := "pi32v2-asr.shkc"
  if write then
    IO.FS.writeBinFile path ⟨code.toArray⟩
  else unless (← IO.FS.readBinFile path).data.toList == code do
    throw <| IO.userError "stale binary checker. Regenerate with --write"
  return p

/-- Compare the decision of the compiled bytecode with the predicate
over decoded instructions. Recognition errors are distinct from denials. -/
private def check (p : Shikaku.Pattern.Validated) (a b c : Asr) : IO Bool := do
  let .ok ok := p.evaluate {} (Raw.input a b c) 82 0 18
    | throw <| IO.userError "binary checker failed to evaluate valid ASRs"
  unless ok == accepts a b c do
    throw <| IO.userError "binary and decoded rules disagree"
  return ok

/-- Omit the candidate to search. Supply its two bytes to check one
proposal directly. Both paths reject unsupported register bindings. -/
private def solve (p : Shikaku.Pattern.Validated) (a b : Asr) (candidate : List String) : IO Unit := do
  let c ← match candidate with
    | [] =>
      let some c := synthesize a b | throw <| IO.userError "no witness for this rule"
      pure c
    | [lo, hi] => instruction lo hi
    | _ => throw <| IO.userError "supply either zero or two candidate bytes"
  unless ← check p a b c do throw <| IO.userError "candidate rejected"
  let (lo, hi) := encode c
  IO.println s!"{lo.toHex} {hi.toHex}"

def main (args : List String) : IO Unit := do
  let source ← IO.FS.readFile "../../examples/asr.shk"
  let bytes ← match Shikaku.compileSource source with
    | .error msg => throw <| IO.userError msg
    | .ok bytes => pure bytes
  unless some bytes == Shikaku.assemble rule do
    throw <| IO.userError "asr.shk differs from the proved tree"
  let rust ← match Shikaku.Rust.bindings source with
    | .error msg => throw <| IO.userError msg
    | .ok rust => pure rust
  let p ← binaryPolicy (args == ["--write"])
  let path := "../../rust/superoptimize/src/checker.rs"
  if args == ["--write"] then
    IO.FS.writeFile path rust
    return
  unless (← IO.FS.readFile path) == rust do
    throw <| IO.userError "stale Rust checker. Regenerate with --write"
  match args with
  | [] =>
    -- Exercise the example, a broken chain, and both sides of the
    -- carry boundary through the actual marker 03 interpreter.
    discard <| check p ⟨3, 0, 7⟩ ⟨3, 3, 1⟩ ⟨3, 0, 8⟩
    discard <| check p ⟨3, 0, 7⟩ ⟨3, 2, 1⟩ ⟨3, 0, 8⟩
    discard <| check p ⟨3, 0, 31⟩ ⟨3, 3, 1⟩ ⟨3, 0, 31⟩
    discard <| check p ⟨3, 0, 31⟩ ⟨3, 3, 1⟩ ⟨3, 0, 0⟩
    let .error .recognition := p.evaluate {} [[0, 0xa7, 0xbb, 0xa1], [0x8b, 0xa8]] 82 0 18
      | throw <| IO.userError "malformed ASR did not fail recognition"
    IO.println "Matched both Shikaku programs and the Rust checker."
  | lo₁ :: hi₁ :: lo₂ :: hi₂ :: rest =>
    solve p (← instruction lo₁ hi₁) (← instruction lo₂ hi₂) rest
  | _ => throw <| IO.userError "expected two source instructions and an optional candidate"
