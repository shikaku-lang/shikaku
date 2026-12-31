import Shikaku.ByteFrontend

/-!
# Which message makes the Rust receiver disagree?

In [the MIDI example](../../examples/midi.shk), changing the last byte
of `90 3C 40` to zero turns a strike into a release. Both messages
match the pattern. Rust must check both decisions, including `false`.
The marker 03 program gives the checker the fixed bits and the rule.
For a useful counterexample we also need the names that went with
the capture addresses, even for fields the decision never reads.
-/

set_option autoImplicit false

namespace Shikaku

/-- Emit a test fixture for one exact byte array. The four header lines
give the format version, input label and byte length, integer captures
in field order, and decimal bytes of the program. Identifiers contain no
whitespace or colons. All remaining bytes reproduce the source, including
comments and any final newline, so a Rust build can detect a stale fixture. -/
def agreement (source : String) : Except String String := do
  let (entry, names) ← Surface.checkModuleWithNames (← Surface.readModule source)

  -- A Rust function of one array cannot supply an extra argument.
  -- Inspect the full interface, since even an unused host field can
  -- impose a contract that never appears in the instruction stream.
  let [((_, path), _)] := entry.inputs.fields
    | throw "agreement requires a single host field"
  let [(0, .exact count)] := entry.contracts
    | throw "agreement requires an exact byte array in bytes:0"
  let some label := (path.splitOn ".").getLast? | throw "missing input name"

  -- With one exact split, each input bit belongs to one field. Literal
  -- bits are fixed. Captured and skipped bits may vary independently.
  -- A second split could constrain the same bits all over again.
  let [⟨0, fields, .exact, []⟩] := entry.patterns
    | throw "agreement requires one exact pattern without a rest"
  for field in fields do
    match field with
    | .skip _ | .bind .. | .literal .. => pure ()
    | .take .. | .discard _ => throw "agreement requires integer fields"

  -- Follow the marker 03 branch of compileProgram on the very entry
  -- that allocated these slots. No source names enter the VM format.
  let program ← Pattern.assemble (Bytes.lower entry) entry.patterns
  let bindings := names.map fun (slot, key) => s!"{slot}:{key}"
  return String.intercalate "\n" ["SHK-AGREEMENT-1", s!"{label} {count}",
    String.intercalate " " bindings, String.intercalate " " (program.map toString), source]

end Shikaku
