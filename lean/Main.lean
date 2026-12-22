import Shikaku.Frontend
import Shikaku.Rust

/-! Compile a text policy, or inspect or specialize SHK v1 bytecode. All file
access lives in this driver. The policy itself has no I/O operations. -/

open Shikaku

/-- Read through EOF so a well-formed prefix cannot hide extra bytes.
Cap each read at the remaining limit plus one byte. -/
private def readBounded (path : String) (limit : Nat) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut data : ByteArray := {}
    repeat
      let block ← h.read (min 4096 (limit + 1 - data.size)).toUSize
      if block.isEmpty then break
      if data.size + block.size > limit then
        throw <| IO.userError s!"{path}: exceeds {limit} bytes"
      data := data ++ block
    return data

private def mnemonic : Op → String
  | .bool b => toString b
  | .flag i => s!"flag:{i}"
  | .word i => s!"word:{i}"
  | .ident i => s!"id:{i}"
  | .lit n => s!"const:{n}"
  | .not => "not"
  | .and => "and"
  | .or => "or"
  | .eqWord => "eq.word"
  | .eqId => "eq.id"
  | .lt => "lt"
  | .le => "le"
  | .within => "within"

/-- Trace the same typed stack effects as validation. Report only
depths, never the dummy results used to check the instruction types. -/
private def inspectProgram (path : String) : IO Unit := do
  let bytes := (← readBounded path 2052).toList
  let some ops := deserialize bytes
    | throw <| IO.userError s!"{path}: invalid header or instruction encoding"
  unless validate bytes do
    throw <| IO.userError s!"{path}: invalid operand stack or result"
  IO.println s!"{bytes.length} bytes, {ops.length} instructions"
  let mut stack : Stack := []
  for (op, pc) in ops.zipIdx do
    let some next := step representatives op stack
      | throw <| IO.userError "validation and execution disagree"
    IO.println s!"{pc}  {stack.length} -> {next.length}  {mnemonic op}"
    stack := next

def main (args : List String) : IO Unit := do
  match args with
  | ["compile", input, output] =>
    let some text := String.fromUTF8? (← readBounded input 65536)
      | throw <| IO.userError s!"{input}: expected UTF-8 source"
    match compileSource text with
    | .error msg => throw <| IO.userError s!"{input}: {msg}"
    | .ok code => IO.FS.writeBinFile output ⟨code.toArray⟩
  | ["inspect", path] => inspectProgram path
  | ["specialize", input, output] =>
    let bytes := (← readBounded input 2052).toList
    -- Every valid SHK v1 program fits the full instruction budget.
    let some p := specialize bytes 1024
      | throw <| IO.userError s!"{input}: invalid SHK v1 bytecode"
    IO.FS.writeFile output (Rust.render p)
  | _ =>
    throw <| IO.userError
      "usage: lake env lean --run Main.lean (compile INPUT OUTPUT | inspect FILE | specialize INPUT OUTPUT)"
