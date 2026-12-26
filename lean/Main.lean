import Shikaku.Frontend
import Shikaku.Rust
import Shikaku.Wasm

/-!
# Follow a policy through the command line

After `lake build`, run these commands from `lean/`.

```sh
lake env lean --run Main.lean compile ../examples/grant.shk .lake/grant.shkc
lake env lean --run Main.lean inspect .lake/grant.shkc
lake env lean --run Main.lean specialize .lake/grant.shkc .lake/grant.rs
lake env lean --run Main.lean wasm .lake/grant.shkc .lake/grant.wasm
```

Look for `3  3 -> 1  within` in the trace. Instruction 3 consumes the
three words loaded by instructions 0 through 2 and leaves one flag.
Open the generated Rust to see the same operation on `words[0]` through
`words[2]`. Which result does the policy return? We still need actual
facts. Supply them to the [Rust evaluator](../rust/examples/eval.rs),
still from `lean/`.

```sh
cargo run --locked --manifest-path ../rust/Cargo.toml --example eval -- \
  .lake/grant.shkc --words 10,30,39 --budget 4
```

Expect `allow`. The grant started at tick 10, so its age at tick 39 is
29 ticks. Change 39 to 40 and the age reaches the 30-tick lifetime.
The evaluator prints `deny` and exits with status 1.

The driver chooses files and reports errors. The [compiler](Shikaku/Frontend.lean)
and [specializer](Shikaku/Specialize.lean) operate on values in memory.
See the [format limits](../docs/GRAMMAR.md#validation-and-budget) and
[Rust checks](../docs/AUDIT.md#check-the-generated-rust). The [Wasm
guide](../docs/WASM.md) explains how to call the binary module.
-/

open Shikaku

/-- Read through EOF so a well-formed prefix cannot hide extra bytes.
Cap each read at the remaining limit plus one byte. -/
private def readBounded (path : String) (limit : Nat) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut data : ByteArray := {}
    repeat
      -- Even when the buffer is exactly full, request one more byte.
      -- EOF accepts a file at the limit. Any extra byte rejects it.
      -- The request never exceeds 4,096 bytes, so it fits in USize.
      let block ← h.read (min 4096 (limit + 1 - data.size)).toUSize
      if block.isEmpty then break
      if data.size + block.size > limit then
        throw <| IO.userError s!"{path}: exceeds {limit} bytes"
      data := data ++ block
    return data

/-- Name one decoded instruction. An inspection trace is in execution
order, so operators appear after the operands they consume. -/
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
  | .sumCmp .eq => "sum.eq"
  | .sumCmp .lt => "sum.lt"
  | .sumCmp .le => "sum.le"
  | .bits .contains => "bits.contains"
  | .bits .intersects => "bits.intersects"

/-- Trace the same typed stack effects as validation. Report only
depths, never the dummy results used to check the instruction types. -/
private def inspectProgram (path : String) : IO Unit := do
  -- Four header bytes plus at most ten bytes for each of at most 1,024
  -- instructions. Decode separately so a bad encoding and an invalid
  -- stack produce different diagnostics.
  let bytes := (← readBounded path maxProgramBytes).toList
  let some ops := deserialize bytes
    | throw <| IO.userError s!"{path}: invalid header or instruction encoding"
  unless validate bytes do
    throw <| IO.userError s!"{path}: invalid operand stack or result"

  -- `validation_iff` in [Validation.lean](Shikaku/Validation.lean) tells
  -- us that any complete facts will do for a successful run. Representative
  -- values let us display the stack depths without reading anyone's facts.
  IO.println s!"{bytes.length} bytes, {ops.length} instructions"
  let mut stack : Stack := []
  for (op, pc) in ops.zipIdx do
    let some next := step representatives op stack
      | throw <| IO.userError "validation and execution disagree"
    IO.println s!"{pc}  {stack.length} -> {next.length}  {mnemonic op}"
    stack := next

/-- `check` validates named source without asking a backend to emit
it. `compile` reads Shikaku v0.2 source (`.shk`). The other commands
start from v0.2 bytecode (`.shkc`), so they can inspect or specialize
a file without its original source. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["check", input] =>
    let some text := String.fromUTF8? (← readBounded input 65536)
      | throw <| IO.userError s!"{input}: expected UTF-8 source"
    match Surface.checkNamed text with
    | .error msg => throw <| IO.userError s!"{input}: {msg}"
    | .ok entry => IO.println s!"checked named policy: {entry.contracts.length} byte inputs"

  | ["compile", input, output] =>
    -- The source limit counts UTF-8 bytes, including comments. Check
    -- that limit before decoding characters or invoking either parser.
    let some text := String.fromUTF8? (← readBounded input 65536)
      | throw <| IO.userError s!"{input}: expected UTF-8 source"
    match compileSource text with
    | .error msg => throw <| IO.userError s!"{input}: {msg}"
    | .ok code => IO.FS.writeBinFile output ⟨code.toArray⟩

  | ["inspect", path] => inspectProgram path

  | [target, input, output] =>
    unless target == "specialize" || target == "wasm" do
      throw <| IO.userError s!"unknown command: {target}"
    let bytes := (← readBounded input maxProgramBytes).toList

    -- The v0.2 limit covers every valid program. A failed specialization
    -- therefore means the bytes are invalid. Only a complete typed predicate
    -- reaches either backend.
    let some p := specialize bytes 1024
      | throw <| IO.userError s!"{input}: invalid Shikaku v0.2 bytecode"
    if target == "wasm" then
      IO.FS.writeBinFile output (Wasm.render p)
      let s := inputs p
      IO.println s!"allowed: {s.flags} flags ({Wasm.flagParams s} i32), {s.words} words, {s.ids} IDs"
    else
      IO.FS.writeFile output (Rust.render p)

  | _ =>
    throw <| IO.userError
      "usage: lake env lean --run Main.lean (check INPUT | compile INPUT OUTPUT | inspect FILE | specialize INPUT OUTPUT | wasm INPUT OUTPUT)"
