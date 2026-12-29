import Shikaku.ByteFrontend

/-!
# Do both front ends and the validated file agree?

Use the [frame](../examples/frame.shk) from issue #50 and the
[AArch64 instruction](../examples/framed-add.shk) from RFC 0004.
The [Rust cases](../rust/tests/binary_patterns.rs) compare these files
with independent byte literals and run the same inputs.
-/

set_option autoImplicit false

open Shikaku

private def build (source : String) : IO (List UInt8) := do
  match compileProgram source with
  | .error msg => throw <| IO.userError s!"{msg} in {source}"
  | .ok bytes => return bytes

private def validate (code : List UInt8) : IO Pattern.Validated := do
  let some p := Pattern.validate code | throw <| IO.userError "invalid pattern file"
  return p

private def expect (actual expected : Except Bytes.Error Bool) : IO Unit := do
  match actual, expected with
  | .ok a, .ok b => if a == b then return
  | .error a, .error b => if a == b then return
  | _, _ => pure ()
  throw <| IO.userError s!"expected {repr expected}, got {repr actual}"

/-- Run each case through the checked source tree as well as the file.
The two examples have no scalar inputs or byte comparisons. No extra
host slots may be required for their captures. -/
private def exampleFile (name : String) (steps reads peak : Nat)
    (cases : List (List UInt8 × Except Bytes.Error Bool)) : IO Unit := do
  let source ← IO.FS.readFile s!"../examples/{name}.shk"
  let .ok entry := Surface.checkNamed source | throw <| IO.userError name
  let code ← build source
  let core ← build (← IO.FS.readFile s!"../examples/{name}.core.shk")
  unless code == core do throw <| IO.userError s!"syntax mismatch for {name}"
  let p ← validate code
  unless p.steps == steps && p.reads == reads && p.peak == peak &&
      p.pairs == 0 && p.inputs.words == 0 && p.contracts.length == 1 do
    throw <| IO.userError s!"incorrect requirements for {name}"
  expect (p.evaluate {} [] steps 0 reads) (.error .missingInput)
  for (xs, result) in cases do
    expect (entry.eval representatives [xs]) result
    expect (p.evaluate {} [xs] steps 0 reads) result
    expect (p.evaluate {} [xs] (steps - 1) 0 reads) (.error .budgetExceeded)
    expect (p.evaluate {} [xs] steps 0 (reads - 1)) (.error .budgetExceeded)
  IO.FS.writeBinFile s!"../{name}.shkc" ⟨code.toArray⟩

private def examples : IO Unit := do
  -- A payload can contain arbitrarily many copies of the trailer
  -- up to the count limit. Only the very last byte is reserved.
  let full := [1, 0x2f, 0xf4] ++ List.replicate 256 (255 : UInt8)
  exampleFile "frame" 15 6 3 [
    ([1, 0x20, 0x24, 0, 0x91, 255], .ok true),
    ([1, 0x20, 4, 0, 0x91, 255], .ok false),
    ([1, 0x20, 4, 255], .ok true),
    ([1, 0x30, 0x24, 0, 0x91, 255], .error .recognition),
    ([1, 0x20, 255], .error .recognition),
    ([], .error .recognition), ([1, 255], .error .recognition),
    (full, .ok true), (full.take 258, .ok false),
    (full ++ [255], .error .lengthMismatch)]

  -- Changing the destination register preserves the instruction
  -- layout. Changing ADD to SUB breaks the fixed opcode field.
  exampleFile "framed-add" 35 10 7 [
    ([1, 0x20, 4, 0, 0x91, 255], .ok true),
    ([1, 0x24, 4, 0, 0x91, 255], .ok false),
    ([1, 0x20, 4, 0, 0xd1, 255], .error .recognition),
    ([1, 0x20, 4, 0, 255], .error .recognition)]

private def shifts : IO Unit := do
  let source ← IO.FS.readFile "../superoptimize/pi32v2/asr-bytes.shk"
  let .ok entry := Surface.checkNamed source | throw <| IO.userError "invalid shift policy"
  let code ← build source
  let p ← validate code
  unless p.steps == 82 && p.pairs == 0 && p.reads == 18 && p.peak == 13 do
    throw <| IO.userError "incorrect shift costs"

  -- For a shift of 31 followed by one, a candidate count of 31
  -- would get the result word right but could change the carry.
  let check := fun (before after : List UInt8) (result : Except Bytes.Error Bool) => do
    expect (entry.eval representatives [before, after]) result
    expect (p.evaluate {} [before, after] 82 0 18) result
  check [0x8b, 0xa7, 0xbb, 0xa1] [0x8b, 0xa8] (.ok true)
  check [0x8b, 0xa7, 0xbb, 0xa1] [0x8c, 0xa8] (.ok false)
  check [0x88, 0xbf, 0x88, 0xa1] [0x88, 0xbf] (.ok false)
  check [0x88, 0xbf, 0x88, 0xa1] [0x88, 0xa0] (.ok true)
  check [0x88, 0xbf, 0x88, 0xa1] [0x88, 0x80] (.error .recognition)
  IO.FS.writeBinFile "../pi32v2-asr.shkc" ⟨code.toArray⟩

private def spans : IO Unit := do
  let named ← build "
    struct Frame { wire: [u8; 0..=5] }
    predicate same(f: Frame) {
        let [a: [u8; 2], b @ .., c: [u8; 1]] = f.wire;
        require bytes_equal(a, b);
        require bytes_equal(c, c);
    }
    entry same { f.wire = bytes:0; }"
  let core ← build "(bounded bytes:0 const:5)
    (split bytes:0 ((take view:5 const:2)) (rest view:6 ((take view:7 const:1)))
      (and (eq.bytes view:5 view:6) (eq.bytes view:7 view:7)))"
  unless named == core do throw <| IO.userError "fixed spans disagree"
  let p ← validate core
  -- Two fixed fields and one split cost three steps. Comparing
  -- their views uses seven more steps and reserves 2 + 1 pairs.
  unless p.steps == 10 && p.pairs == 3 && p.reads == 0 do
    throw <| IO.userError "incorrect span costs"
  let run := fun xs n => p.evaluate {} [xs] 10 n 0
  expect (run [1, 2, 1, 2, 9] 3) (.ok true)
  expect (run [1, 2, 9] 3) (.ok false)
  expect (run [1, 2] 3) (.error .recognition)
  expect (run [1, 2, 1, 2, 9] 2) (.error .budgetExceeded)

private def boundaries : IO Unit := do
  -- The high and low nibbles do not contribute to the 64-bit field.
  -- Its value uses four bits from each end and seven whole bytes.
  let wide ← validate (← build "(bounded bytes:0 const:10)
    (split bytes:0 ((_ const:4) (bits:3 const:64) (_ const:4)) end
      (eq.word bits:3 const:18446744073709551615))")
  let full := 15 :: List.replicate 7 (255 : UInt8) ++ [240]
  expect (wide.evaluate {} [full] 7 0 9) (.ok true)
  expect (wide.evaluate {} [full] 7 0 8) (.error .budgetExceeded)
  expect (wide.evaluate {} [full ++ [0]] 7 0 9) (.error .recognition)
  expect (wide.evaluate {} [full.take 8] 7 0 9) (.error .recognition)

  -- Sibling splits can reuse a source name. Even a true disjunct
  -- cannot bypass the second split or negate its recognition failure.
  let p ← validate (← build "(bounded bytes:0 const:1)
    (or (split bytes:0 ((bits:0 const:8)) end true)
        (not (split bytes:0 ((const:1 const:4) (bits:0 const:4)) end false)))")
  expect (p.evaluate {} [[16]] p.steps 0 3) (.ok true)
  expect (p.evaluate {} [[32]] p.steps 0 3) (.error .recognition)
  let empty ← validate (← build "(bounded bytes:0 const:1) (split bytes:0 () end true)")
  expect (empty.evaluate {} [[]] 2 0 0) (.ok true)
  expect (empty.evaluate {} [[0]] 2 0 0) (.error .recognition)

  -- Reserve the host's last address even if it occurs after a split.
  let late ← validate (← build "(exact bytes:0 const:1)
    (split bytes:0 ((bits:0 const:8)) end (eq.word bits:0 word:255))")
  expect (late.evaluate {} [[1]] 5 0 1) (.error .missingInput)
  expect (late.evaluate {words := List.replicate 256 2} [[1]] 5 0 1) (.ok false)

private def invalid : IO Unit := do
  for source in [
      "(split bytes:0 ((const:16 const:4) (_ const:4)) end true)",
      "(split bytes:0 ((bits:0 const:0)) end true)",
      "(split bytes:0 ((_ const:65)) end true)",
      "(split bytes:0 ((_ const:4)) (rest _ ((_ const:4))) true)",
      "(split bytes:0 ((_ const:4) (take _ const:1) (_ const:4)) end true)",
      "(split bytes:0 ((take view:0 const:2)) (rest _ ((take _ const:1))) true)",
      "(split bytes:0 ((bits:0 const:4) (bits:0 const:4)) end true)",
      "(split bytes:0 ((take view:0 const:0)) (rest view:0 ()) true)",
      "(split bytes:0 ((bits:0 const:8)) end (eq.word bits:0 const:256))",
      "(split view:0 () (rest view:0 ()) true)",
      "(and (split bytes:0 ((bits:0 const:8)) end true) (eq.word bits:0 const:1))",
      "(split bytes:0 () end true false)"] do
    if let .ok _ := compileProgram ("(bounded bytes:0 const:2) " ++ source) then
      throw <| IO.userError s!"unexpectedly accepted {source}"

def main : IO Unit := do
  examples
  shifts
  spans
  boundaries
  invalid
  IO.println "Checked binary patterns, both syntaxes, and validated outcomes."
