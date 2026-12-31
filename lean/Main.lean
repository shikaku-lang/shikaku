import Shikaku.Agreement
import Shikaku.Aot
import Shikaku.ByteFrontend
import Shikaku.Interface
import Shikaku.Wasm

/-!
# Follow a policy through the command line

After `lake build`, run these commands from `lean/`.

```sh
lake env lean --run Main.lean compile ../examples/grant.shk .lake/grant.shkc
lake env lean --run Main.lean inspect .lake/grant.shkc
lake env lean --run Main.lean specialize .lake/grant.shkc .lake/grant.rs
lake env lean --run Main.lean aot ../examples/quota.shk .lake/quota_aot.rs
lake env lean --run Main.lean bindings ../examples/status.shk .lake/status_bindings.rs
lake env lean --run Main.lean agreement ../examples/midi.shk ../examples/midi.shk.agreement
lake env lean --run Main.lean interface ../examples/status.shk .lake/status.shki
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

In the [agreement fixture](Shikaku/Agreement.lean), `message 3` gives
the name and byte length of the Rust input. `253:velocity` connects
the last field of the MIDI message to the local word used in the rule.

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

/-- Trace the shared decision stream. A marker 03 program has already
spent one step per field and split. Local addresses do not add inputs. -/
private def inspectDecision (p : Bytes.Validated) (start : Nat) (layout : Pattern.Layout) :
    IO Unit := do
  let byteName := fun i => if (layout.views.lookup i).isSome then s!"view:{i}" else s!"bytes:{i}"
  let mut stack : Stack := []
  let mut pc := start
  for leaf in p.ops do
    let some next := step representatives (leaf.resolve []) stack
      | throw <| IO.userError "validation and inspection disagree"
    let d := stack.length
    match leaf with
    | .scalar (.word i) =>
      let kind := if layout.words.contains i then "bits" else "word"
      IO.println s!"{pc}  {d} -> {next.length}  {kind}:{i}"
    | .scalar op => IO.println s!"{pc}  {d} -> {next.length}  {mnemonic op}"
    | .size i =>
      IO.println s!"{pc}  {d} -> {d+1}  {byteName i}"
      IO.println s!"{pc+1}  {d+1} -> {d+1}  len"
      pc := pc + 1
    | .same i j cost =>
      IO.println s!"{pc}  {d} -> {d+1}  {byteName i}"
      IO.println s!"{pc+1}  {d+1} -> {d+2}  {byteName j}"
      IO.println s!"{pc+2}  {d+2} -> {d+1}  eq.bytes ({cost} pairs)"
      pc := pc + 2
    stack := next
    pc := pc + 1

/-- The host supplies all declared byte inputs, including unused ones. -/
private def inspectRows (rows : List (UInt8 × Bytes.Contract)) : IO Unit := do
  for (i, c) in rows do
    let kind := match c with
      | .exact _ => "exact"
      | .bounded _ => "bounded"
    IO.println s!"bytes:{i} {kind} {c.limit}"

private def inspectBytes (path : String) (bytes : List UInt8) : IO Unit := do
  let some p := Bytes.validate bytes
    | throw <| IO.userError s!"{path}: invalid marker 02 program"
  IO.println s!"{bytes.length} bytes, {p.steps} instructions, peak {p.peak}, {p.pairs} byte pairs"
  inspectRows p.contracts
  inspectDecision p 0 {}

/-- Print core fields using their wire addresses. A span of one byte
and an eight-bit integer have different uses in the decision. -/
private def fieldText : Pattern.Field → String
  | .skip w => s!"(_ const:{w})"
  | .bind w i => s!"(bits:{i} const:{w})"
  | .literal w n => s!"(const:{n} const:{w})"
  | .discard n => s!"(take _ const:{n})"
  | .take i n => s!"(take view:{i} const:{n})"

private def fieldsText (fs : List Pattern.Field) : String :=
  "(" ++ String.intercalate " " (fs.map fieldText) ++ ")"

/-- Display both work budgets in addition to the step count. Print
each split in order. Derived addresses refer to earlier captures. -/
private def inspectPatterns (path : String) (bytes : List UInt8) : IO Unit := do
  let some p := Pattern.validate bytes
    | throw <| IO.userError s!"{path}: invalid marker 03 program"
  IO.println s!"{bytes.length} bytes, {p.steps} instructions, peak {p.peak}, {p.pairs} byte pairs, {p.reads} field byte reads"
  inspectRows p.contracts
  IO.println s!"{p.layout.words.length} local words, {p.layout.views.length} local views"
  let mut pc := 0
  for s in p.splits do
    let src := if (p.contracts.lookup s.source).isSome then "bytes" else "view"
    let tail := match s.rest with
      | .exact => "end"
      | .discard => s!"(rest _ {fieldsText s.back})"
      | .bind i => s!"(rest view:{i} {fieldsText s.back})"
    IO.println s!"{pc}  split {src}:{s.source} {fieldsText s.front} {tail}"
    pc := pc + 1 + s.front.length + s.back.length
  inspectDecision p.body pc p.layout

/-- Trace the same typed stack effects as validation. Report only
depths, never the dummy results used to check the instruction types. -/
private def inspectProgram (path : String) : IO Unit := do
  -- Read at most the larger envelope. Each format still enforces
  -- its own limits, regardless of the file name or source syntax.
  let bytes := (← readBounded path Pattern.maxBytes).toList
  if let 0x53 :: 0x48 :: 0x4b :: 3 :: _ := bytes then
    return ← inspectPatterns path bytes
  if let 0x53 :: 0x48 :: 0x4b :: 2 :: _ := bytes then
    return ← inspectBytes path bytes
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

/-- The source limit counts UTF-8 bytes, including comments. Check
that limit before decoding characters or invoking either parser. -/
private def readSource (input : String) : IO String := do
  let some text := String.fromUTF8? (← readBounded input 65536)
    | throw <| IO.userError s!"{input}: expected UTF-8 source"
  return text

/-- Both binary outputs must come from checked source. -/
private def writeBinary (input output : String)
    (emit : String → Except String (List UInt8)) : IO Unit := do
  match emit (← readSource input) with
  | .error msg => throw <| IO.userError s!"{input}: {msg}"
  | .ok code => IO.FS.writeBinFile output ⟨code.toArray⟩

/-- `check` validates named source without asking a backend to emit
it. `aot`, `bindings`, and `interface` need named source to recover nominal
types. `agreement` needs it for input and capture names. The compiler
accepts either syntax. Inspection accepts all three formats, while Rust
and Wasm specialization require marker 01. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["check", input] =>
    match Surface.checkNamed (← readSource input) with
    | .error msg => throw <| IO.userError s!"{input}: {msg}"
    | .ok entry => IO.println s!"checked named policy: {entry.contracts.length} byte inputs"

  | ["aot", input, output] =>
    match Rust.aot (← readSource input) with
    | .error msg => throw <| IO.userError s!"{input}: {msg}"
    | .ok moduleText => IO.FS.writeFile output moduleText

  | ["bindings", input, output] =>
    match Rust.bindings (← readSource input) with
    | .error msg => throw <| IO.userError s!"{input}: {msg}"
    | .ok moduleText => IO.FS.writeFile output moduleText

  | ["agreement", input, output] =>
    match agreement (← readSource input) with
    | .error msg => throw <| IO.userError s!"{input}: {msg}"
    | .ok fixture => IO.FS.writeBinFile output fixture.toUTF8

  | ["compile", input, output] => writeBinary input output compileProgram
  | ["interface", input, output] => writeBinary input output Surface.interfaceBytes

  | ["inspect", path] => inspectProgram path

  | [target, input, output] =>
    unless target == "specialize" || target == "wasm" do
      throw <| IO.userError s!"unknown command: {target}"
    let bytes := (← readBounded input Pattern.maxBytes).toList
    if bytes.take 4 == [0x53, 0x48, 0x4b, 2] || bytes.take 4 == [0x53, 0x48, 0x4b, 3] then
      throw <| IO.userError s!"{input}: {target} requires scalar bytecode (marker 01)"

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
      "usage: lake env lean --run Main.lean (check INPUT | compile INPUT OUTPUT | agreement INPUT OUTPUT | interface INPUT OUTPUT | bindings INPUT OUTPUT | aot INPUT OUTPUT | inspect FILE | specialize INPUT OUTPUT | wasm INPUT OUTPUT)"
