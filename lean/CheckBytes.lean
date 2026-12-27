import Shikaku.ByteFrontend

/-!
# What survives a round trip through the bytecode file?

Compile both spellings of [fingerprint](../examples/fingerprint.shk)
and [upload window](../examples/upload-window.shk). Compare their bytes
with the [Rust test vectors](../rust/tests/byte_inputs.rs), then supply
only the file and the host inputs to the [Lean VM](Shikaku/ByteVM.lean).
-/

set_option autoImplicit false

open Shikaku

private def build (source : String) : IO (List UInt8) := do
  match compileProgram source with
  | .ok bytes => return bytes
  | .error msg => throw <| IO.userError msg

private def validated (bytes : List UInt8) : IO Bytes.Validated := do
  let some p := Bytes.validate bytes | throw <| IO.userError "rejected byte program"
  return p

private def expect (actual expected : Except Bytes.Error Bool) : IO Unit := do
  match actual, expected with
  | .ok a, .ok b => if a == b then return
  | .error a, .error b => if a == b then return
  | _, _ => pure ()
  throw <| IO.userError s!"expected {repr expected}, got {repr actual}"

/-- The table is sorted even though the candidate at slot 1 loads first.
Keep the literal independent of the assembler and decoder. -/
private def fingerprint : List UInt8 := [
  0x53, 0x48, 0x4b, 2, 2, 0,
  0, 0, 32, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 64, 0, 0, 0, 0, 0, 0, 0,
  16, 1, 16, 0, 18, 0]

private def examples : IO Unit := do
  let pair (name : String) : IO (List UInt8) := do
    let named ← build (← IO.FS.readFile s!"../examples/{name}.shk")
    let core ← build (← IO.FS.readFile s!"../examples/{name}.core.shk")
    unless named == core do throw <| IO.userError s!"syntax mismatch for {name}"
    return named
  let status ← pair "status"
  unless status.take 4 == [0x53, 0x48, 0x4b, 1] && (← pair "fingerprint") == fingerprint do
    throw <| IO.userError "wrong scalar marker or fingerprint bytes"

  -- Compare against the independent model. Budget failures precede
  -- missing inputs, which in turn precede an invalid length in slot 0.
  let p ← validated fingerprint
  unless p.steps == 3 && p.peak == 2 && p.pairs == 32 do
    throw <| IO.userError "wrong fingerprint requirements"
  let x := List.replicate 32 (7 : UInt8)
  for xs in [[], [[]], [[], x], [x, []], [x, x], [x, x.set 31 0], [x, x ++ x ++ [0]]] do
    for (steps, pairs) in [(2, 32), (3, 31), (3, 32)] do
      expect (p.evaluate {} xs steps pairs) (Bytes.fingerprint xs[0]? xs[1]? steps pairs)

  -- 4,096 = 16 * 256 in the table. Execution measures the actual
  -- 12 bytes and compares a mathematical sum even at word overflow.
  let upload ← pair "upload-window"
  unless upload == [0x53, 0x48, 0x4b, 2, 1, 0, 0, 1, 0, 16, 0, 0, 0, 0, 0, 0,
      2, 0, 2, 1, 16, 0, 17, 0, 13, 2] do throw <| IO.userError "wrong upload bytes"
  let q ← validated upload
  unless q.steps == 5 && q.peak == 3 && q.pairs == 0 && q.inputs.words == 2 do
    throw <| IO.userError "wrong upload requirements"
  for (a, b) in [(10, 2), (10, 3), (UInt64.ofNat (2^64 - 1), 1)] do
    expect (q.evaluate { words := [a, b] } [x.take 12] 5 0) (.ok (decide (a.toNat + b.toNat ≤ 12)))
  expect (q.evaluate { words := [0] } [List.replicate 4097 0] 5 0) (.error .missingInput)

/-- Keep the length result live while a complete scalar subtree runs.
The [grant](../examples/grant.shk) needs three words in order. The byte
compiler must preserve that order and the AND that follows it. -/
private def mixedGrant : IO Unit := do
  let named ← build "
    struct Request { data: [u8; 0..=4], start: u64, lifetime: u64, now: u64 }
    predicate accept(r: Request) {
        require len(r.data) == 4;
        require within(r.start, r.lifetime, r.now);
    }
    entry accept { r.data = bytes:0; r.start = word:0; r.lifetime = word:1; r.now = word:2; }"
  let core ← build "(bounded bytes:0 const:4)
    (and (eq.word (len bytes:0) const:4) (within word:0 word:1 word:2))"

  -- The contract bounds slot 0 at four bytes. Four instructions compare
  -- its actual length with 4. Three loads, WITHIN, and AND complete the
  -- nine steps. The flag under the three words brings the peak to four.
  let expected : List UInt8 := [
    0x53, 0x48, 0x4b, 2, 1, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0,
    16, 0, 17, 0, 4, 4, 8, 0, 2, 0, 2, 1, 2, 2, 12, 0, 6, 0]
  unless named == expected && core == expected do
    throw <| IO.userError "wrong scalar instructions in byte program"
  let p ← validated named
  unless p.steps == 9 && p.peak == 4 && p.pairs == 0 && p.inputs.words == 3 do
    throw <| IO.userError "wrong mixed grant requirements"

  -- A short payload denies even at the last valid tick. It cannot hide
  -- a missing clock. The exclusive endpoint denies a full payload too.
  let check (words : List UInt64) (n : Nat) :=
    p.evaluate { words := words } [List.replicate n 0] 9 0
  expect (check [10, 30, 39] 4) (.ok true)
  expect (check [10, 30, 40] 4) (.ok false)
  expect (check [10, 30, 39] 3) (.ok false)
  expect (check [10, 30] 3) (.error .missingInput)

/-- Reversing the entry order puts Full at zero. An invalid selector
would make both arms false, so negating the match exposes a missing
selector guard. The unused three-bit word must also stay in range. -/
private def guards : IO Unit := do
  let p ← validated (← build "
    enum Mode { Compare, Full }
    struct Data { n: uint<3>, a: [u8; 0..=8], b: [u8; 4] }
    predicate accept(m: Mode, x: Data) {
        require !match m {
            Mode::Compare => bytes_equal(x.a, x.b),
            Mode::Full => len(x.a) == 4,
        };
    }
    entry accept { m = word:1 [Full, Compare]; x.n = word:0; x.a = bytes:2; x.b = bytes:0; }")
  let xs : Bytes.Table := [[1, 2, 3, 4], [99], [0, 2, 3, 4]]
  let run (n m : UInt64) := p.evaluate { words := [n, m] } xs p.steps 4
  expect (run 7 1) (.ok true)
  expect (run 7 0) (.ok false)
  expect (run 8 1) (.ok false)
  expect (run 7 2) (.ok false)

  -- The inactive comparison still reserves four pairs and needs its
  -- first view. Slot 1 is an unconstrained gap in the byte table.
  expect (p.evaluate { words := [7, 0] } xs p.steps 3) (.error .budgetExceeded)
  expect (p.evaluate { words := [7, 0] } (xs.set 0 []) p.steps 4) (.error .lengthMismatch)

private def boundaries : IO Unit := do
  -- Reversing all 256 declarations tests sorting and both count bytes.
  -- Even a constant decision must check the unused final slot.
  let rows := String.join ((List.range 256).reverse.map fun i => s!"(exact bytes:{i} const:0)")
  let all ← validated (← build (rows ++ "true"))
  let xs : Bytes.Table := List.replicate 255 []
  expect (all.evaluate {} xs 1 0) (.error .missingInput)
  expect (all.evaluate {} (xs ++ [[]]) 1 0) (.ok true)
  expect (all.evaluate {} (xs ++ [[1]]) 1 0) (.error .lengthMismatch)

  -- One comparison can reserve the whole counter. Repeating it must
  -- fail during compilation, before any payload could be allocated.
  let largest := "(bounded bytes:0 const:18446744073709551615)"
  let same := "(eq.bytes bytes:0 bytes:0)"
  let p ← validated (← build (largest ++ same))
  unless p.pairs.toNat == 2^64 - 1 do throw <| IO.userError "truncated pair count"
  for bad in [largest ++ "(and " ++ same ++ same ++ ")", same, largest ++ largest ++ "true",
      "true" ++ largest, "(exact bytes:0 word:0) true", largest ++ "(eq.bytes bytes:0 bytes:1)",
      largest ++ "(within word:0 (len bytes:0) word:1)", largest ++ "(bits.contains (len bytes:0) const:1)"] do
    if let .ok _ := compileProgram bad then throw <| IO.userError s!"compiled {bad}"

  -- The fingerprint has 26 header and table bytes, then three steps.
  -- Add negations or keep n flags live under the two views.
  let repeatOp (n : Nat) (op arg : UInt8) := (List.replicate n [op, arg]).flatten
  let long := fingerprint ++ repeatOp 1021 5 0
  let deep (n : Nat) := fingerprint.take 26 ++ repeatOp n 0 1 ++ fingerprint.drop 26 ++ repeatOp n 6 0
  unless (← validated long).steps == 1024 && (← validated (deep 30)).peak == 32 do
    throw <| IO.userError "incorrect instruction or stack limit"

  -- The raw VM treats length as an ordinary word. A bit test is
  -- well-typed here even though the source grammar rejected it above.
  let header := fingerprint.take 26
  let bits ← validated (header ++ [16, 0, 17, 0, 4, 32, 15, 0])
  expect (bits.evaluate {} [List.replicate 32 0, []] 4 0) (.ok true)

  -- Use a constant result to isolate the table checks. No undeclared
  -- loads can hide a duplicate or descending slot index.
  let constant := header ++ [0, 1]
  if Shikaku.validate constant || Shikaku.validate ([0x53, 0x48, 0x4b, 1] ++ fingerprint.drop 26) then
    throw <| IO.userError "scalar validator accepted byte contracts or instructions"
  for bad in [long ++ [5, 0], deep 31, fingerprint.take 25, fingerprint.take 4 ++ [0, 0, 0, 1],
      constant.set 5 1, constant.set 6 1, constant.set 6 2, constant.set 7 2,
      fingerprint.set 27 2, fingerprint.set 30 9, fingerprint.set 31 1] do
    if (Bytes.validate bad).isSome then throw <| IO.userError s!"accepted {bad.take 32}"

def main : IO Unit := do
  examples
  mixedGrant
  guards
  boundaries
