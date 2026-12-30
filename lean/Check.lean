import Shikaku

/-!
# Text compiler checks and cross-language vectors

Does the file you compiled actually contain the bytes that Lean proved
correct? `checkSurface` compiles [status.shk](../examples/status.shk) and
[status.core.shk](../examples/status.core.shk) and compares both results
with the literal in [Status.lean](Shikaku/Status.lean). `--binaries` also
reads back the files written by the [command line driver](Main.lean).

`checkCaveat` compares [caveat.shk](../examples/caveat.shk) with
[`CaveatExample.bytes`](Shikaku/Caveat.lean). The [Rust host test](../rust/tests/caveat.rs)
reads the emitted caveat file in CI and tests recognition and execution.

`checkGenerics` checks [lease.shk](../examples/lease.shk) against ten
handwritten bytes and rejects ill-typed variants with the same layout.

`checkQuota` compares the [sum comparison](../examples/quota.shk) and
its explicit window spelling with the [proved bytes](Shikaku/Quota.lean).

`checkWords` compares the [upload policy](../examples/upload.shk) with
its core expression and exercises both encodings of word literals.

`checkBytes` runs the [RFC 0002](../rfcs/0002-byte-inputs.md) examples
against the Lean model, independently of the parser and bytecode.

What should those bytes do on a real input? Find `cert-end` in
[status.txt](../rust/tests/fixtures/status.txt). The clock reads 500 Unix
seconds, exactly the exclusive end of the certificate. The expected
`false` comes from [`ShellGuard.allowed`](Shikaku/Reference.lean).
The [Rust test](../rust/tests/status.rs) reads the row and checks both
the interpreter and the generated function against that answer.

These are executable examples. See the [audit guide](../docs/AUDIT.md#make-the-proof-fail)
for changes caught by the checks here and changes caught by proofs.
-/

set_option autoImplicit false

open Shikaku ShellGuard ShellGuard.Examples

/-- Exercise both executable scalar compilers on the same source, including
the cases at the stack and instruction limits. Compare failures as well as
successes so that a changed reason for rejection is visible. -/
private def compareScalar (source : String) : IO (Except String (List UInt8)) := do
  let actual := compileSource source
  match actual, ScalarWitness.referenceSource source with
  | .ok a, .ok b => if a == b then return actual
  | .error a, .error b => if a == b then return actual
  | _, _ => pure ()
  throw <| IO.userError s!"scalar compilers disagree on {source.take 70}"

/-- Keep a compiler error visible when a positive example fails. -/
private def requireOk (source : String) : IO (List UInt8) := do
  match ← compareScalar source with
  | .error e => throw <| IO.userError e
  | .ok bytes => return bytes

/-- Negative tests require rejection, independently of diagnostic wording. -/
private def reject (source : String) : IO Unit := do
  if let .ok _ := ← compareScalar source then
    throw <| IO.userError s!"unexpectedly compiled: {source.take 70}"

/-- Wrap `true` in `count` copies of a prefix, closing each parenthesis.
Choosing `(not ` or `(and true ` lets us stress different limits. -/
private def nested (op : String) (count : Nat) : String :=
  String.join (List.replicate count op) ++ "true" ++ String.ofList (List.replicate count ')')

/-- The core parser can reject instruction 1,025 before assembly.
Start with typed trees to exercise the assembler's own limits too. -/
private def checkAssemblyLimits : IO Unit := do
  let check (p : Expr .flag) (steps : Nat) (accept : Bool) : IO Unit := do
    let bytes := assemble p
    unless (compile p).length == steps && bytes.isSome == accept &&
        bytes == ScalarWitness.referenceAssembly p do
      throw <| IO.userError s!"wrong assembly result at {steps} instructions"

  -- One literal and 1,023 negations use one slot and the entire budget.
  let full := (List.range 1023).foldl (fun p _ => Expr.not p) (.bool true)
  check full 1024 true
  check (.not full) 1025 false

  -- Each outer AND adds one live flag and two instructions. At depth
  -- 32 the program has 32 literals and 31 ANDs, well below the budget.
  let deep := (List.range 31).foldl (fun p _ => Expr.and (.bool true) p) (.bool true)
  check deep 63 true
  check (.and (.bool true) deep) 65 false

open Shikaku.Bytes in
/-- Check the fingerprint and upload examples at their boundaries.
Admission errors must remain distinguishable from a negative decision. -/
private def checkBytes : IO Unit := do
  let check (actual expected : Except Shikaku.Bytes.Error Bool) : IO Unit := do
    match actual, expected with
    | .ok a, .ok b => if a == b then return
    | .error a, .error b => if a == b then return
    | _, _ => pure ()
    throw <| IO.userError s!"fingerprint: expected {repr expected}, got {repr actual}"

  -- Zero is a valid bound in both forms. Neither admits a single byte.
  let some x := admit (.exact 0) [] | throw <| IO.userError "empty array rejected"
  let some y := admit (.bounded 0) [] | throw <| IO.userError "empty slice rejected"
  unless equal x y && (admit (.exact 0) [0]).isNone && (admit (.bounded 0) [0]).isNone do
    throw <| IO.userError "incorrect zero-length contract"

  -- Sharing a maximum says nothing about the actual lengths.
  let some short := admit (.bounded 2) [1] | throw <| IO.userError "short slice rejected"
  let some long := admit (.bounded 2) [1, 0] | throw <| IO.userError "full slice rejected"
  if equal short long then throw <| IO.userError "slice comparison padded a prefix"

  -- Equal prefixes are insufficient: only length 32 matches. Then
  -- change exactly one octet at each position without changing length.
  let bytes (n : Nat) := List.replicate n (0xff : UInt8)
  let expected := some (bytes 32)
  for n in List.range 65 do
    check (fingerprint expected (some (bytes n)) 3 32) (.ok (n == 32))
  for i in List.range 32 do
    check (fingerprint expected (some ((bytes 32).set i 0)) 3 32) (.ok false)

  -- Reserve 32 pairs even for an empty candidate. Check both budgets
  -- before coverage, and coverage before inspecting any present length.
  check (fingerprint none none 2 32) (.error .budgetExceeded)
  check (fingerprint none none 3 31) (.error .budgetExceeded)
  check (fingerprint expected (some []) 3 31) (.error .budgetExceeded)
  check (fingerprint (some []) none 3 32) (.error .missingInput)
  check (fingerprint (some (bytes 31)) expected 3 32) (.error .lengthMismatch)
  check (fingerprint (some (bytes 33)) expected 3 32) (.error .lengthMismatch)
  let oversized := fingerprint expected (some (bytes 65)) 3 32
  check (oversized.map (!·)) (.error .lengthMismatch)
  check (oversized.map (fun _ => true)) (.error .lengthMismatch)

  -- A 12-byte payload ends at 12, not at its upper bound of 4,096.
  -- Compare against a natural sum, including a sum that would wrap to zero.
  let some payload := admit (.bounded 4096) (bytes 12)
    | throw <| IO.userError "short upload rejected"
  let maximum := UInt64.ofNat (2^64 - 1)
  for (o, k) in [(10, 2), (10, 3), (12, 0), (12, 1), (13, 0), (maximum, 1)] do
    unless payload.len == 12 && Shikaku.Bytes.fits payload o k == decide (o.toNat + k.toNat ≤ 12) do
      throw <| IO.userError s!"wrong upload decision at offset {o}, count {k}"

  -- The maximum total fits. One more pair does not, even when each
  -- individual charge fits. This test needs no corresponding payloads.
  let half := UInt64.ofNat (2^63)
  unless totalCharge [maximum, 0] == some maximum && totalCharge [half, half] == none do
    throw <| IO.userError "incorrect byte-pair budget at the word limit"

/-- Exercise the named frontend directly. The scalar compiler used by
`reject` rejects even a valid byte policy. [CheckBytes](CheckBytes.lean)
exercises the corresponding marker 02 programs. -/
private def checkByteSyntax : IO Unit := do
  let checked (source : String) : IO Surface.Checked := do
    match Surface.checkNamed source with
    | .ok entry => return entry
    | .error msg => throw <| IO.userError s!"unexpected frontend error: {msg}"
  let bad (source : String) : IO Unit := do
    if let .ok _ := Surface.checkNamed source then
      throw <| IO.userError s!"frontend accepted invalid source: {source.take 180}"
  let expect (actual wanted : Except Bytes.Error Bool) : IO Unit := do
    match actual, wanted with
    | .ok a, .ok b => if a == b then return
    | .error a, .error b => if a == b then return
    | _, _ => pure ()
    throw <| IO.userError s!"byte frontend: expected {repr wanted}, got {repr actual}"

  -- Reuse one checked tree for all snapshots. The RFC model receives
  -- the two slots separately and uses its own preparation function.
  let source ← IO.FS.readFile "../examples/fingerprint.shk"
  let fingerprint ← checked source
  let tag := List.replicate 32 (7 : UInt8)
  for n in List.range 66 do
    let candidate := List.replicate n (7 : UInt8)
    expect (fingerprint.eval representatives [tag, candidate])
      (Bytes.fingerprint (some tag) (some candidate) 3 32)
  for i in List.range 32 do
    expect (fingerprint.eval representatives [tag, tag.set i 8]) (.ok false)
  expect (fingerprint.eval representatives [[]]) (.error .missingInput)
  expect (fingerprint.eval representatives [[], tag]) (.error .lengthMismatch)
  reject source

  -- Moving the expected field to slot 2 leaves slot 0 unconstrained.
  -- The third view must now satisfy the exact length contract.
  let swapped ← checked (source.replace "bytes:0" "bytes:2")
  expect (swapped.eval representatives [[], [], tag]) (.ok false)
  expect (swapped.eval representatives [tag, tag, []]) (.error .lengthMismatch)

  -- The upload example must use the current length, even at the word
  -- boundary. Compare with addition in Nat, independently of lowering.
  let uploadSource ← IO.FS.readFile "../examples/upload-window.shk"
  let upload ← checked uploadSource
  for (offset, count) in [(10, 2), (10, 3), (12, 0), (UInt64.ofNat (2^64 - 1), 1)] do
    let f : FiniteFacts := { words := [offset, count] }
    expect (upload.eval f.total [tag.take 12]) (.ok (decide (offset.toNat + count.toNat ≤ 12)))
  reject uploadSource

  -- Unused fields are mandatory before disjunction or negation.
  -- The last policy has no byte operations at all. It still cannot
  -- be emitted as a scalar program without losing its contract.
  let byteSample (test : String) :=
    "struct R { a: [uint<8>; 0], b: [u8; 0..=4], ok: bool } " ++
    "predicate p(r: R) { require " ++ test ++ "; } " ++
    "entry p { r.ok = flag:0; r.b = bytes:1; r.a = bytes:0; }"
  let yes : Facts := { representatives with flags := fun _ => true }
  for test in ["!bytes_equal(r.a, r.b,)", "r.ok || bytes_equal(r.a, r.b)", "r.ok"] do
    let entry ← checked (byteSample test)
    expect (entry.eval yes [[], [1]]) (.ok true)
    expect (entry.eval yes [[], tag]) (.error .lengthMismatch)
    expect (entry.eval yes [[]]) (.error .missingInput)
    reject (byteSample test)

  -- Both orientations of a binary comparison and all three sum
  -- positions accept length terms. The empty view has length zero.
  for test in ["0 == len(r.a,)", "len(r.b) != 0", "len(r.a) < len(r.b)",
      "len(r.a) + 1 <= len(r.b)", "0 + len(r.b) == 1", "len(r.a) < 1 + len(r.b)"] do
    let entry ← checked (byteSample test)
    expect (entry.eval yes [[], [1]]) (.ok true)
  for test in ["r.a", "r.a == r.a", "r.a != 0", "len(r.ok) == 0",
      "bytes_equal(r.a, r.ok)", "len(r.b)", "bytes_equal(r.a, r.b, r.a)",
      "within(len(r.b), 1, 2)", "contains_bits(len(r.b), 1)", "0 <= len(r.b) < 2"] do
    bad (byteSample test)

  -- A length can exceed 64; a width sharing that parameter cannot.
  -- Reject wrong kinds and malformed ranges even in unused records.
  let good := byteSample "r.ok"
  for ty in ["[u8]", "[u16; 1]", "[u<8>; 1]", "[uint<7>; 1]",
      "[u8; 0..1]", "[u8; 1..=2]", "[u8; 0.. =2]",
      "[u8; 0. .=2]", "[u8; 01]", "[u8; M]", "[u8; 18446744073709551616]"] do
    bad (good.replace "[u8; 0..=4]" ty)
  for decl in ["struct Bad([u8; 16]);", "enum Bad { Tag([u8; 1]) }",
      "struct Bad<T> { x: [u8; T] }",
      "struct S<const N: nat> { x: [u8; N], y: uint<N> } struct Bad { s: S<65> }"] do
    bad (decl ++ good)
  for address in ["bytes:0", "bytes:256", "id:1", "word:1"] do
    bad (good.replace "bytes:1" address)
  bad (good.replace "r.b = bytes:1;" "")
  discard <| checked (good.replace "0..=4" "0..=18446744073709551615")

  -- Infer N from the declared bound, not the length supplied later.
  -- Whole-parameter calls retain their names alongside both built-ins.
  let generic :=
    "struct Box<T> { item: T } " ++
    "predicate len<const N: nat>(b: Box<[u8; 0..=N]>) { require len(b.item) == 0; } " ++
    "predicate bytes_equal<T>(a: Box<T>, b: Box<T>) { require 0 + 0 == 0; } " ++
    "predicate p(a: Box<[u8; 0..=0]>, b: Box<[u8; 0..=0]>) { " ++
    "require len(a); require bytes_equal(a, b); require bytes_equal(a.item, b.item); } " ++
    "entry p { a.item = bytes:0; b.item = bytes:1; }"
  let entry ← checked generic
  expect (entry.eval yes [[], []]) (.ok true)
  bad (generic.replace "b: Box<[u8; 0..=0]>" "b: Box<[u8; 0]>")
  bad (generic.replace "b: Box<[u8; 0..=0]>" "b: Box<[u8; 0..=1]>")
  bad (generic.replace "0 + 0 == 0" "bytes_equal(a.item, b.item)")

  -- An inactive arm cannot excuse an invalid input. A valid payload
  -- still follows the host's selector order through a negated call.
  let choice := "enum Op { Skip, Verify } struct V { x: [u8; 1], y: [u8; 0..=1] } " ++
    "predicate p(o: Op, v: V) { require match o { Op::Verify => !bytes_equal(v.x, v.y), " ++
    "Op::Skip => len(v.x) == 1, }; } " ++
    "entry p { o = flag:0 [Skip, Verify]; v.x = bytes:0; v.y = bytes:1; }"
  let selected ← checked choice
  let no : Facts := { representatives with flags := fun _ => false }
  expect (selected.eval yes [[7], [7]]) (.ok true)
  expect (selected.eval no [[7], [7]]) (.ok false)
  expect (selected.eval yes [[7], tag]) (.error .lengthMismatch)

/-- Exercise the [core grammar](../docs/GRAMMAR.md#core-expressions)
and the exact points where the format limits start rejecting programs. -/
private def checkFrontend : IO Unit := do
  -- Invalid tokens, bad arity, and mismatched operands must fail.
  -- A lone word or identifier is well typed as a value but cannot
  -- answer a yes-or-no question at the root of a policy.
  for bad in ["", "; comment", "true false", "flag:256", "flag:", "flag:01",
              "word:0", "id:0", "(and true)", "(and true false true)", "(not true",
              "((not true))", "(or true word:1)", "(lt id:0 id:1)", "(eq.id word:0 id:0)",
              "(within word:0 word:1)", "(not const:1)", "true)", "(call true)", "flag:１"] do
    reject bad

  -- Check ordering, comments, and the encodings absent from the status policy.
  let small ← requireOk "(or false; ignored\r\n(and true(lt const:1\tword:255)))"
  unless small == [83, 72, 75, 1, 0, 0, 0, 1, 4, 1, 2, 255, 10, 0, 6, 0, 7, 0] do
    throw <| IO.userError "incorrect literal, connective, or comparison encoding"

  -- The five ASCII bytes in `true;` plus 65,531 comment bytes reach
  -- the source limit without changing the one-instruction program.
  let maxText := "true;" ++ String.ofList (List.replicate 65531 'x')
  discard <| requireOk maxText
  reject (maxText ++ "x")

  -- One literal plus 1,023 negations fills the instruction budget.
  -- Each negation replaces its argument, so the peak depth stays one.
  discard <| requireOk (nested "(not " 1023)
  reject (nested "(not " 1024)

  -- A right-nested AND keeps each left operand live until the innermost
  -- literal arrives. That makes 31 pending operands plus one, or 32 slots.
  discard <| requireOk (nested "(and true " 31)
  reject (nested "(and true " 32)

/-- What would be lost by reconstructing the interface from bytecode?
Check an unread ID, a selector, and two different byte contracts even
though this first Rust emitter accepts none of those record shapes. -/
private def checkBindings : IO Unit := do
  let inspect (source : String) : IO Surface.Interface := do
    let .ok checked := Surface.checkNamed source | throw <| IO.userError "invalid entry"
    if let .ok _ := Rust.bindings source then
      throw <| IO.userError s!"unexpected Rust support for {checked.inputs.name}"
    if let .ok _ := Rust.aot source then
      throw <| IO.userError s!"unexpected direct Rust support for {checked.inputs.name}"
    return checked.inputs
  let lease ← inspect (← IO.FS.readFile "../examples/lease.shk")
  let some (path, field) := lease.slot "id" 3 | throw <| IO.userError "missing unused ID"
  unless path == ("x", "resource") && field.ty == .app "JobId" [] &&
      field.storage == .app "id" [] && lease.params.lookup "x" == some (.app "Lease" [field.ty]) do
    throw <| IO.userError "lost the concrete lease type"

  let caveat ← inspect (← IO.FS.readFile "../examples/caveat.shk")
  unless (caveat.choices.lookup "c").map (·.order) == some ["ReadOnly", "ExpiresAt"] do
    throw <| IO.userError "lost the entry selector order"
  let bytes ← inspect (← IO.FS.readFile "../examples/fingerprint.shk")
  unless (bytes.slot "bytes" 0).map (·.2.storage) == some (.app "[u8;]" [.num 32]) &&
      (bytes.slot "bytes" 1).map (·.2.storage) == some (.app "[u8;0..=]" [.num 64]) do
    throw <| IO.userError "lost byte contracts in the interface"

  -- The entry, not source order, determines the packing. Swapping
  -- slots changes the adapter even when the table lengths agree.
  let source := "struct Sample { type: uint<4>, spare: id }
    predicate ordered(a: Sample, b: Sample) { require a.type < b.type; }
    entry ordered { b.type = word:255; a.type = word:1; b.spare = id:4; a.spare = id:6; }"
  let emit (s : String) : IO String := do
    match Rust.bindings s with
    | .ok out => return out
    | .error msg => throw <| IO.userError msg
  let out ← emit source
  let change := source.replace "b.type = word:255; a.type = word:1;"
  unless out == (← emit (change "a.type = word:1; b.type = word:255;")) &&
      out != (← emit (change "a.type = word:255; b.type = word:1;")) &&
      out.contains "pub r#type: ::core::primitive::u64" && out.contains "[::core::primitive::u64; 256]" do
    throw <| IO.userError "unstable or truncated Rust layout"

  -- A slot swap can reorder the narrow guards. It must preserve
  -- the named comparison, both guards, and the const signature.
  for input in [source, change "a.type = word:255; b.type = word:1;"] do
    let direct ← IO.ofExcept (Rust.aot input)
    unless direct.contains "pub const fn ordered(" &&
        direct.contains "self.a.r#type < self.b.r#type" &&
        direct.contains "self.a.r#type <= 15u64" && direct.contains "self.b.r#type <= 15u64" &&
        !direct.contains "PROGRAM" && !direct.contains "pack(" do
      throw <| IO.userError "direct Rust retained a table layout or lost field identity"
  let ids ← IO.ofExcept (Rust.aot (source.replace "a.type < b.type" "a.spare == b.spare"))
  unless ids.contains "pub fn ordered(" do
    throw <| IO.userError "ID comparison is unavailable in a Rust 1.85 constant"
  if let .ok _ := Rust.aot (source.replace "ordered" "self") then
    throw <| IO.userError "unsupported method name"

  -- A spare ID still appears in the record. Only comparing it needs
  -- array equality, which Rust 1.85 cannot call during constant evaluation.
  let compareIds ← emit (source.replace "a.type < b.type" "a.spare == b.spare")
  unless out.contains "pub const fn allowed(" && compareIds.contains "pub fn allowed(" do
    throw <| IO.userError "constant evaluation must follow the specialized loads"

  -- A listing keeps each instruction on one line. The operand of
  -- CONST64 is reserved, then all eight bytes follow in little-endian
  -- order. A byte that looks like an opcode still belongs to the word.
  let listing := "struct Record { n: u64 }
    predicate p(r: Record) {
      require contains_bits(r.n, 255);
      require intersects_bits(r.n, 256);
      require r.n + 1 <= 18446744073709551615;
    }
    entry p { r.n = word:255; }"
  let .ok [("sample.rs", adapter), ("sample_program.rs", program)] :=
      Rust.splitBindings listing "sample"
    | throw <| IO.userError "could not generate split Rust bindings"
  unless adapter.contains "::core::include!(\"sample_program.rs\");" &&
      program.contains "WORD, 255, // r.n" && program.contains "CONST, 255," &&
      program.contains "CONST64, 0, 0, 1, 0, 0, 0, 0, 0, 0, // 256" &&
      program.contains "CONST64, 0, 255, 255, 255, 255, 255, 255, 255, 255," &&
      program.contains "BITS, CONTAINS," && program.contains "BITS, INTERSECTS," &&
      program.contains "SUM_CMP, SUM_LE," && !program.contains "const FLAG:" do
    throw <| IO.userError "incorrect Rust instruction listing"
  if let .ok _ := Rust.splitBindings listing "../sample" then
    throw <| IO.userError "accepted a path in a Rust binding name"

  discard <| inspect (source.replace "Sample" "Inputs")
  discard <| inspect (source.replace "type" "self")
  discard <| inspect ((source.replace "spare: id" "spare: [u8; 4]").replace "id:" "bytes:")
  discard <| inspect ("struct Inner { value: id } " ++
    ((source.replace "spare: id" "spare: Inner").replace ".spare =" ".spare.value ="))
  if let .ok _ := Rust.aot (← IO.FS.readFile "../examples/status.core.shk") then
    throw <| IO.userError "accepted unnamed inputs for direct Rust"
  if let .ok _ := Rust.bindings (← IO.FS.readFile "../examples/status.core.shk") then
    throw <| IO.userError "accepted unnamed inputs"

/-- Check named syntax against independently written core expressions.
Matching bytes tests slot choices and evaluation order as well as the
shape of the parsed predicate. See [calls and layout](../docs/TYPES.md#calls-layout-and-erasure). -/
private def checkSurface : IO (List UInt8) := do
  -- Reuse one helper with different actual parameters. The inner 'a'
  -- deliberately shadows the entry's 'a'. Neither declaration order nor
  -- first use determines which input table slot the helper reads.
  let source := "entry both { a.ok = flag:255; b.ok = flag:0; }
    predicate both(a: F, b: F) { require live(b); require !live(a); }
    predicate live(a: F) { require a.ok; }
    struct F { ok: bool, } // end"
  unless (← requireOk source) == (← requireOk "(and flag:0 (not flag:255))") do
    throw <| IO.userError "predicate argument binding changed"

  -- Pin the grouping and the scope of each negation against the core
  -- syntax. The stack holds n pending values before the first of n - 1
  -- right-associated ORs, so 32 alternatives fit and 33 exceed the limit.
  let replaceBody := fun (body : String) => source.replace "live(b); require !live(a)" body
  let choices := replaceBody "!live(a) || b.ok || !live(b)"
  let expected := "(or (not flag:255) (or flag:0 (not flag:0)))"
  unless (← requireOk choices) == (← requireOk expected) do
    throw <| IO.userError "disjunction grouping or negation changed"
  let many := fun (n : Nat) =>
    replaceBody (String.intercalate " || " (List.replicate n "live(a)"))
  discard <| requireOk (many 32)
  reject (many 33)
  for bad in ["|", "| |", "|||", "|| missing(b) ||", "|| both(a, b) ||"] do
    reject (choices.replace "||" bad)
  reject (replaceBody "live(a) ||")

  -- A positive start and an age of at most 60 seconds use a 61-second
  -- half-open interval. Both constants must remain in the program.
  let window := "struct Time(u64);
    struct Report { start: Time, now: Time }
    predicate fresh(r: Report) {
      require 0 < r.start;
      require within(r.start, 61, r.now);
    }
    entry fresh { r.start = word:0; r.now = word:1; }"
  let bounds := "(and (lt const:0 word:0) (within word:0 const:61 word:1))"
  unless (← requireOk window) == (← requireOk bounds) do
    throw <| IO.userError "literal comparison or window changed"
  let upper := window.replace "0 < r.start" "r.start == 255"
  unless (← requireOk upper) ==
      (← requireOk (bounds.replace "lt const:0 word:0" "eq.word word:0 const:255")) do
    throw <| IO.userError "right-hand literal changed"
  for bad in ["00", "18446744073709551616", "-1", "1x"] do
    reject (upper.replace "255" bad)
    reject (window.replace "61" bad)
  reject (window.replace "now: Time" "now: u64")
  reject (replaceBody "live(a) || b.ok == 0")
  let withId := (window.replace "now: Time" "now: id").replace "word:1" "id:1"
  reject (withId.replace "within(r.start, 61, r.now)" "r.now == 1")

  -- Mutate a known-good module, so an unrelated syntax error in a
  -- shared wrapper cannot make a whole group of negative tests pass.
  for (before, after) in [
      ("a.ok = flag:255;", ""), ("flag:255", "flag:256"), ("flag:255", "flag:00"),
      ("flag:255", "word:0"), ("flag:255", "flag:0"), ("b.ok =", "a.ok ="),
      ("entry both", "entry missing"), ("b: F", "a: F"), ("ok: bool", "ok: Missing"),
      ("ok: bool", "ok: bool, ok: bool"), ("live(b)", "live(a, b)"),
      ("live(b)", "missing(b)"), ("live(b)", "live(c)"), ("a.ok;", "b.ok;"),
      ("a.ok;", "a.typo;"), ("a.ok;", "a.ok"), ("require a.ok;", ""),
      ("a.ok;", "live(a);"), ("a.ok;", "both(a, a);"),
      ("struct F", "struct F { x: bool } struct F"),
      ("// end", "entry both {}"), ("// end", "garbage"),
      ("// end", "predicate unused(f: F) { require f.ok; }")] do
    reject (source.replace before after)
  reject (source.replace "live(a: F)" "live(a: Other)" ++ "\nstruct Other { ok: bool }")

  -- Acyclic doubling can still expand exponentially. A nine-level tree
  -- uses 512 loads and 511 ANDs. A tenth level exceeds the v0.2 limit.
  let mut defs := "struct F { ok: bool } predicate p0(f: F) { require f.ok; }"
  for i in [:10] do
    let call := s!"require p{i}(f);"
    defs := defs ++ s!" predicate p{i+1}(f: F)" ++ " { " ++ call ++ call ++ " }"
    let moduleText := defs ++ s!" entry p{i+1}" ++ " { f.ok = flag:0; }"
    if i == 8 then
      unless (← requireOk moduleText).length == 4 + 2 * 1023 do
        throw <| IO.userError "incorrect predicate expansion size"
    if i == 9 then reject moduleText

  -- The named file, core expression, and proved literal are
  -- independent inputs. Do not regenerate any of them from another.
  let status ← IO.FS.readFile "../examples/status.shk"
  let core ← requireOk (← IO.FS.readFile "../examples/status.core.shk")
  let code ← requireOk status
  unless core == Status.program do
    throw <| IO.userError "core status bytes differ from the proved program"
  unless code == core do
    throw <| IO.userError "named status bytes differ from the core program"

  -- Check distinctions erased by assembly. Job and window identifiers
  -- share a byte width, and Unix seconds and monotonic ticks both fit
  -- in words. Only the source checker still knows their declared types.
  reject (status.replace "q.job == g.job" "q.job == g.window")
  reject (status.replace "q.job == g.job" "q.job < g.job")
  reject (status.replace "facts.unix <" "facts.elapsed <")
  reject (status.replace "grant.lifetime, facts.elapsed" "grant.lifetime, facts.unix")
  reject (status.replace "grant.reader !=" "grant.reader ! =")
  return code

/-- Check [generic leases](../docs/GENERICS.md) before erasure. The
resource type affects acceptance even though the VM only reads deadlines. -/
private def checkGenerics : IO Unit := do
  let lease ← IO.FS.readFile "../examples/lease.shk"
  let bytes ← requireOk lease
  unless bytes == Lease.program do
    throw <| IO.userError "lease must compare words 0 and 1"

  -- The current caller supplies two JobIds. It cannot justify equality
  -- for an arbitrary T, or unify two independent caller parameters A, B.
  let test := "a.until <= b.until"
  for (before, after) in [
      ("y: Lease<JobId>", "y: Lease<WindowId>"), ("Lease<JobId>", "Lease"),
      ("Lease<JobId>", "Lease<>"), ("Lease<JobId>", "Lease<JobId, JobId>"),
      ("Lease<T> {", "Lease<T,T> {"),
      ("expires_no_later<T>", "expires_no_later<T,U>"), ("resource: T", "resource: T<JobId>"),
      (test, "a.resource == b.resource"), ("x.resource = id:3;", "")] do
    reject (lease.replace before after)
  reject ((lease.replace "predicate check(" "predicate check<T>(").replace "Lease<JobId>" "Lease<T>")
  reject ((lease.replace "expires_no_later(x, y)" "relay(x, y)") ++
    "predicate relay<A,B>(x: Lease<A>, y: Lease<B>) { require expires_no_later(x, y); }")

  -- A concrete field of a nested record may be read at the entry, but
  -- the generic helper cannot assume that every resource has this field.
  let jobs := ((lease.replace "Lease<JobId>" "Lease<Job>").replace
    ".resource =" ".resource.id =") ++ "struct Job { id: JobId }"
  let inspect := jobs.replace "require expires_no_later" "require x.resource.id == y.resource.id;
    require expires_no_later"
  unless (← requireOk inspect) == (← requireOk "(and (eq.id id:3 id:4) (le word:0 word:1))") do
    throw <| IO.userError "wrong nested lease slots"
  reject (jobs.replace test "a.resource.id == b.resource.id")
  reject (jobs.replace "y.resource.id" "x.resource.id")
  reject (jobs.replace "id:4" "id:3")

  -- Compare the concrete schema leaves of all three Proofbuf examples
  -- before unused resources disappear. Unlike the ID itself, a Job
  -- has a nested field, even though both end in the same scalar.
  let principals := (((lease.replace "Lease<JobId>" "Lease<Principal>").replace
    "id:3" "word:3").replace "id:4" "word:4") ++ "struct Principal(u64);"
  for (policy, field, ty) in [(lease, "resource", "JobId"), (jobs, "resource.id", "JobId"),
                             (principals, "resource", "Principal")] do
    let .ok m := Surface.readModule policy | throw <| IO.userError "invalid lease source"
    let some entry := m.predicates.lookup m.entry | throw <| IO.userError "missing lease entry"
    let .ok leaves := Surface.Schema.check m entry | throw <| IO.userError "invalid lease schema"
    let expected := ["x", "y"].flatMap fun root =>
      [((root, field), Surface.TypeExpr.app ty []), ((root, "until"), .app "Timestamp" [])]
    unless leaves == expected && (← requireOk policy) == Lease.program do
      throw <| IO.userError s!"unexpected lease layout for {ty}"

  -- Tag's parameter is phantom. The callee's T is Tag<T> in the
  -- caller's scope. The two expansions must keep different flag slots,
  -- and the enum payload binder must still read the caller's override.
  let tagged := "struct Tag<T> { ok: bool }
    enum Mode { Check, Override(bool) }
    predicate use<T>(x: Tag<T>, y: Tag<T>, m: Mode) {
      require match m { Mode::Check => x.ok, Mode::Override(v) => v };
    }
    predicate relay<T>(x: Tag<Tag<T>>, m: Mode) { require use(x, x, m); }
    predicate p(a: Tag<Tag<id>>, b: Tag<Tag<u64>>, m: Mode) {
      require relay(a, m);
      require relay(b, m);
    }
    entry p { a.ok = flag:0; b.ok = flag:1; m = flag:2 [Check, Override]; m.Override = flag:3; }"
  let core := "(and (or (and flag:2 flag:0) (and (not flag:2) flag:3))
                    (or (and flag:2 flag:1) (and (not flag:2) flag:3)))"
  unless (← requireOk tagged) == (← requireOk core) do
    throw <| IO.userError "generic call reused another instance's slots"
  reject (tagged.replace "relay(b, m)" "use(a, b, m)")
  reject (tagged.replace "Tag<Tag<u64>>" "Tag<Tag<Mode>>")
  reject (tagged.replace "Override(v) => v" "Override(T) => T")

  -- Check unused declarations too. A growing cycle never repeats a
  -- concrete type, so waiting for an exact instance to recur is unsound.
  for bad in ["struct Bad<T> { next: Bad<Lease<T>> }",
      "struct A { b: B } struct B { a: A }", "struct Bad<T> { x: Unknown<T> }",
      "struct Bad<JobId> { x: JobId }", "struct Bad<T>(id);", "enum Bad<T> { A(T) }"] do
    reject (lease ++ bad)

  -- Each Duo doubles the leaf count, even when only one leaf is read.
  -- Eight levels use all 256 flag slots. At greater depths, give the
  -- leftmost leaf in each subtree a slot, including the one the policy reads.
  -- A 31-level product must fail without enumerating 2^31 leaves.
  let mut paths := ["x"]
  let mut ty := "bool"
  for _ in [:8] do
    paths := paths.flatMap fun p => [p ++ ".l", p ++ ".r"]
    ty := "Duo<" ++ ty ++ ">"
  let tree := fun extra =>
    let t := String.join (List.replicate extra "Duo<") ++ ty ++
      String.join (List.replicate extra ">")
    let branch := String.join (List.replicate extra ".l")
    let slots := String.join (paths.zipIdx.map fun (p, i) => s!"{p}{branch} = flag:{i};")
    let leaf := "x.r.r.r.r.r.r.r.r" ++ branch
    "struct Duo<T> { l: T, r: T } predicate p(x: " ++ t ++
      ") { require " ++ leaf ++ "; } entry p {" ++ slots ++ "}"
  unless (← requireOk (tree 0)) == (← requireOk "flag:255") do
    throw <| IO.userError "wrong last leaf of a full flag table"
  reject (tree 1)
  reject (tree 23)

/-- Compare the bytes from [narrow.shk](../examples/narrow.shk) with
the fixed vector in the proof. The Rust and Wasm tests use the same
input ranges, but compute the expected sum independently in u128. -/
private def checkNarrowQuota : IO Unit := do
  let source ← IO.FS.readFile "../examples/narrow.shk"
  let bytes ← requireOk source

  -- The body has one sum comparison. Each field adds one outer AND.
  -- Rotate the bindings without changing any slot assignments.
  let core := "(and (and (and (sum.le word:0 word:1 word:2)
    (le word:0 const:15)) (le word:1 const:15)) (le word:2 const:31))"
  let reordered := (source.replace "q.used = word:0;" "").replace "q.limit = word:2;"
    "q.limit = word:2; q.used = word:0;"
  unless bytes == Widths.quotaProgram && bytes == (← requireOk core) &&
      bytes == (← requireOk reordered) do
    throw <| IO.userError "width checks differ from the proved quota vector"

  -- Exhaust 16 x 16 x 32 valid triples, then include each field's
  -- first invalid word and the largest host word in each position.
  -- Compare in Nat even when the mathematical sum needs 65 bits.
  let counters := List.range 17 ++ [2^64 - 1]
  for a in counters do
    for b in counters do
      for c in List.range 33 ++ [2^64 - 1] do
        let facts : FiniteFacts := { words := [a.toUInt64, b.toUInt64, c.toUInt64] }
        let expected := decide (a < 16 ∧ b < 16 ∧ c < 32 ∧ a + b ≤ c)
        unless executeFinite facts bytes 16 == some expected do
          throw <| IO.userError s!"narrow quota disagrees at {a}, {b}, {c}"
  unless executeFinite { words := [16, 0] } bytes 16 == none &&
      executeFinite { words := [16, 0, 16] } bytes 15 == none do
    throw <| IO.userError "a width denial hid missing input or an insufficient budget"

/-- A constraint on the entry must survive even if the policy ignores
the value or negates the only test on it. Use one raw word so the
input and cost changes from narrowing are visible. -/
private def checkWidths : IO Unit := do
  let policy := fun ty test =>
    "struct R { ok: bool, n: " ++ ty ++ " }
     predicate p(r: R) { require " ++ test ++ "; }
     entry p { r.ok = flag:0; r.n = word:0; }"

  -- The same 64-bit comparison needs no guard. At widths 9 through
  -- 63 the maximum needs a wide literal but still costs one step.
  for n in [1, 4, 8, 9, 13, 16, 32, 63, 64] do
    let ty := s!"uint<{n}>"
    let last : Nat := 2^n - 1
    let src := policy ty "r.n == r.n"
    let bytes ← requireOk src
    let steps := if n == 64 then 3 else 7
    let size := 4 + 2 * steps + (if n > 8 && n < 64 then 8 else 0)
    let allows := fun (x : Nat) => executeFinite { words := [x.toUInt64] } bytes steps
    unless bytes.length == size && allows 0 == some true && allows last == some true &&
        (n == 64 || allows (last + 1) == some false) do
      throw <| IO.userError s!"incorrect bound or cost for {ty}"
    if [8, 16, 32, 64].contains n then
      unless bytes == (← requireOk (policy s!"u{n}" "r.n == r.n")) do
        throw <| IO.userError s!"alias changed {ty}"
  -- Only the four fixed aliases abbreviate uint. With no declaration
  -- for u, the old spelling must fail even on an unread field.
  for ty in ["u<4>", "uint<0>", "uint<65>", "uint<01>", "uint<18446744073709551616>", "uint<N>",
             "uint<1 + 1>", "uint<r.n>", "uint", "uint<>", "uint<4,5>", "u8<4>", "u13"] do
    reject (policy ty "r.ok")
  reject (policy "uint<1>" "r.n")

  -- A check inside empty would become a grant under negation. A check
  -- in just one branch would miss the true alternative. The last body
  -- never reads r.n at all.
  let negated := policy "uint<4>" "!empty(r)" ++
    " predicate empty(r: R) { require r.n == 0; }"
  for src in [negated, policy "uint<4>" "r.ok || r.n == 1", policy "uint<4>" "r.ok"] do
    let bytes ← requireOk src
    let eval := fun words => executeFinite { flags := [true], words := words } bytes 1024
    unless eval [15] == some true && eval [16] == some false && (eval []).isNone do
      throw <| IO.userError "missing or malformed input escaped a width check"

  -- Inactive payloads still need in-range public padding. An arm can
  -- use its binder in a bit test, but the mask must fit that payload.
  let arms := "enum E { Skip, Mask(uint<3>) }
    predicate p(e: E) { require match e {
      E::Skip => 0 + 0 == 0, E::Mask(n) => contains_bits(n, 4) }; }
    entry p { e = word:0 [Skip, Mask]; e.Mask = word:1; }"
  let code ← requireOk arms
  let apply := fun words => executeFinite { words := words } code 1024
  unless apply [0, 0] == some true && apply [0, 8] == some false &&
      apply [1, 4] == some true && apply [1, 3] == some false &&
      apply [2, 0] == some false && (apply [0]).isNone do
    throw <| IO.userError "bad selector or narrow arm payload"
  reject (arms.replace "n, 4" "n, 8")
  for name in ["uint", "u8"] do
    reject (arms.replace "Mask(n) => contains_bits(n, 4)"
      s!"Mask({name}) => contains_bits({name}, 4)")

/-- Width equality is stricter than comparability. In a generic
declaration, a literal must fit every substitution, and two names
need not be equal just because the entry happens to instantiate both
at the same width. -/
private def checkWidthTypes : IO Unit := do
  let sample ← IO.FS.readFile "../examples/counter.shk"
  let count ← requireOk sample
  unless count == (← requireOk "(and (and (lt word:0 word:1)
      (le word:0 const:255)) (le word:1 const:255))") do
    throw <| IO.userError "wrong counter instantiation"
  reject (sample.replace "b: Sample<8>" "b: Sample<16>")
  reject (sample.replace "Sample<8>" "Sample<u8>")
  let body := "before.count < after.count"
  discard <| requireOk (sample.replace body "contains_bits(before.count, 1)")
  for invalid in ["before.count < 2", "2 < after.count", "contains_bits(before.count, 2)",
                  "intersects_bits(4, after.count)"] do
    reject (sample.replace body invalid)

  -- Forward the width through another declaration. The intermediate
  -- type can be used only as a phantom argument and still needs checking.
  let outer := "struct Outer<const M: nat> { inner: Sample<M> }
    struct Phantom<T, const L: nat> { ok: bool }"
  discard <| requireOk (sample ++ outer ++ "struct Good { p: Phantom<Outer<1>, 65> }")
  for bad in ["struct Bad { i: Outer<65> }", "struct Bad { p: Phantom<Outer<0>, 8> }",
              "struct Bad<N> { i: Sample<N> }", "struct Bad<const N: nat> { a: N }",
              "struct Bad { p: Phantom<4, 1> }", "struct Bad { p: Phantom<u16, u8> }",
              "struct Bad<const N: nat, N> { n: uint<N> }", "struct Bad<u8> { ok: bool }",
              "struct Bad { i: Sample<18446744073709551616> }", "struct Bad(uint<65>);",
              "enum Bad { A(uint<0>) }", "struct uint { x: bool }", "struct u8(id);",
              "struct Bad<uint> { ok: bool }", "struct Bad<const uint: nat> { ok: bool }"] do
    reject (sample ++ outer ++ bad)

  -- Infer a width inside a type argument and normalize its alias
  -- before matching. In a generic body, distinct N and M remain
  -- distinct even if both actual arguments are u8 at the entry.
  let boxed := "struct Box<T> { x: T }
    predicate pair<const N: nat>(a: Box<uint<N>>, b: Box<uint<N>>) {
      require contains_bits(a.x, b.x);
    }
    predicate relay<const N: nat, const M: nat>(a: Box<uint<N>>, b: Box<uint<M>>) {
      require a.x <= b.x;
    }
    predicate check(a: Box<u8>, b: Box<uint<8>>) { require pair(a,b); require relay(a,b); }
    entry check { a.x = word:0; b.x = word:1; }"
  discard <| requireOk boxed
  for bad in ["pair(a,b)", "contains_bits(a.x, b.x)", "within(a.x, 1, b.x)"] do
    reject (boxed.replace "a.x <= b.x" bad)
  reject (boxed.replace "pair<const N: nat>" "pair<const N: nat, const X: nat>")

  -- Comparisons widen only plain integers. A wrapped four-bit field
  -- keeps its own name and still rejects raw 16 and the literal 16.
  let fields := "struct Version(uint<4>); struct Length(uint<4>);
    struct R { a: Version, b: Length, c: uint<4>, d: u8 }
    predicate p(r: R) { require r.a == 4; require 5 <= r.b; require r.c < r.d; }
    entry p { r.a = word:0; r.b = word:1; r.c = word:2; r.d = word:3; }"
  let code ← requireOk fields
  unless executeFinite { words := [4, 5, 15, 16] } code 1024 == some true &&
      executeFinite { words := [4, 16, 15, 16] } code 1024 == some false do
    throw <| IO.userError "lost a nominal field's range"
  for bad in ["r.a == r.b", "r.a < r.c", "r.b < 16", "16 <= r.c",
              "contains_bits(r.c, r.d)", "contains_bits(r.a, 1)",
              "r.c + r.a <= r.d", "within(r.c, 1, r.d)"] do
    reject (fields.replace "r.c < r.d" bad)
  discard <| requireOk (fields.replace "r.c < r.d" "r.c <= r.d < r.c")
  discard <| requireOk (fields.replace "r.c < r.d" "r.c + 16 <= r.d")

/-- Normalizing the spelling of a scalar must not make a previously
valid type too deep. Conversely, even unused narrow fields must be
included in the preflight cost of the emitted program. -/
private def checkWidthLimits : IO Unit := do
  -- 31 record constructors and one scalar fill the depth budget.
  -- Type and constant arguments share the 32-position list limit.
  let nestedType := fun depth ty => String.join (List.replicate depth "Box<") ++
    ty ++ String.join (List.replicate depth ">")
  let phantom := fun ty =>
    "struct Box<T> { ok: bool } predicate p(x: " ++ ty ++
    ") { require x.ok; } entry p { x.ok = flag:0; }"
  for ty in ["u64", "uint<64>"] do
    unless (← requireOk (phantom (nestedType 31 ty))) == [83, 72, 75, 1, 1, 0] do
      throw <| IO.userError "width changed the depth of a scalar"
    reject (phantom (nestedType 32 ty))
  let params := String.intercalate "," ((List.range 31).map fun i => s!"T{i}")
  let tag := fun last => "struct Tag<" ++ params ++ ",const N: nat" ++ last ++ "> { x: uint<N> }"
  discard <| requireOk (phantom "Box<u8>" ++ tag "")
  reject (phantom "Box<u8>" ++ tag ",T")

  -- The quota body needs four instructions. Another 255 x 4
  -- instructions fit exactly; a 256th guard would exceed 1,024.
  let many := fun n =>
    let fields := (List.range n).map fun i => s!"n{i}: uint<4>"
    let bindings := (List.range n).map fun i => s!"x.n{i} = word:{i};"
    "struct R { " ++ String.intercalate "," fields ++
      " } predicate p(x: R) { require x.n0 + x.n1 <= x.n2; } entry p {" ++
      String.join bindings ++ "}"
  let full ← requireOk (many 255)
  unless full.length == 4 + 2 * 1024 &&
      executeFinite { words := List.replicate 255 0 } full 1024 == some true do
    throw <| IO.userError "narrow input guards exhausted the stack or cost too much"
  reject (many 256)

/-- Exercise the actual text parser as well as the arithmetic identity.
Keep the three slots fixed when changing the spelling of the condition. -/
private def checkQuota : IO Unit := do
  let source ← IO.FS.readFile "../examples/quota.shk"
  let test := "q.used + q.request <= q.limit"
  let body := fun s => source.replace test s
  let expanded := body "q.used <= q.limit; require !crosses_limit(q)" ++
    "predicate crosses_limit(q: Quota) { require within(q.used, q.request, q.limit); }"
  unless (← requireOk expanded) == Quota.windowProgram &&
      (← requireOk (body "q.used+q.request<=q.limit")) == Quota.program do
    throw <| IO.userError "quota differs from the proved byte strings"

  -- Check the order of loads and the polarity independently of the
  -- parser. Swapping a strict comparison complements the inclusive one.
  let forms : List (String × UInt8 × Bool) :=
    [(test, 2, false), ("q.used + q.request < q.limit", 1, false),
     ("q.used + q.request == q.limit", 0, false), ("q.used + q.request != q.limit", 0, true),
     ("q.limit <= q.used + q.request", 1, true), ("q.limit < q.used + q.request", 2, true),
     ("q.limit == q.used + q.request", 0, false), ("q.limit != q.used + q.request", 0, true)]
  for (expression, selector, invert) in forms do
    let cmp := ["sum.eq", "sum.lt", "sum.le"][selector.toNat]!
    let core := s!"({cmp} word:0 word:1 word:2)"
    let bytes ← requireOk (body expression)
    let expected : List UInt8 := [83, 72, 75, 1, 2, 0, 2, 1, 2, 2, 13, selector] ++
      (if invert then [5, 0] else [])
    unless bytes == expected && bytes == (← requireOk (if invert then s!"(not {core})" else core)) do
      throw <| IO.userError s!"unexpected lowering of {expression}"

  for valid in ["255 + 0 == 255", "255 + 1 == 256", "q.used + 0 == q.used",
                "0 < 1 + q.request", "18446744073709551615 < 18446744073709551615 + 1"] do
    let code ← requireOk (body valid)
    unless executeFinite { words := [3, 0] } code 5 == some true do
      throw <| IO.userError s!"incorrect literal sum: {valid}"
  for bad in ["q.used + q.request", "q.used + q.request + q.used <= q.limit",
              test ++ " < q.limit", test ++ " + 1", "q.used + 1 > q.limit",
              "1 < 2", "18446744073709551616 + q.request <= q.limit", "q.used + 01 <= q.limit",
              "q.limit == -1 + q.used", "!" ++ test] do
    reject (body bad)

  -- Keep the slot type correct so rejection tests the arithmetic
  -- operands, not the entry. Even three identical nominal types fail.
  let nominal := "struct Bytes(u64); " ++ source
  for name in ["used", "request", "limit"] do
    reject (nominal.replace (name ++ ": u64") (name ++ ": Bytes"))
  reject (nominal.replace ": u64" ": Bytes")
  reject ((source.replace "request: u64" "request: id").replace "word:1" "id:1")
  reject ((source.replace "limit: u64" "limit: bool").replace "word:2" "flag:0")

  -- A sum requiring 65 bits is false, so its negation is true. The
  -- alternative checks equality at the limit without forming the sum.
  let maximum := UInt64.ofNat (2^64 - 1)
  let wide : FiniteFacts := { words := [maximum, 1, maximum] }
  let negated ← requireOk ((source.replace "entry fits" "entry over") ++
    "predicate over(q: Quota) { require !fits(q); }")
  let either ← requireOk (body (test ++ " || q.used == q.limit"))
  unless executeFinite wide Quota.program 4 == some false &&
      executeFinite wide negated 5 == some true &&
      executeFinite wide either 1024 == some true do
    throw <| IO.userError "a mathematical overflow must be an ordinary false condition"

  -- A true first arm masks the comparison's answer but cannot remove
  -- its loads. A payload binder is a word only inside its own arm.
  let arms := "enum Mode { Skip, Check(u64) }
    struct Q { used: u64, request: u64, limit: u64 }
    predicate p(m: Mode, q: Q) {
      require match m {
        Mode::Skip => 0 <= q.used,
        Mode::Check(n) => q.used + q.request <= q.limit,
      };
    }
    entry p {
      m = flag:0 [Skip, Check]; m.Check = word:3;
      q.used = word:0; q.request = word:1; q.limit = word:2;
    }"
  let bytes ← requireOk arms
  unless executeFinite { wide with flags := [true] } bytes 1024 == some true &&
      executeFinite { wide with flags := [false] } bytes 1024 == some false &&
      executeFinite { flags := [true], words := [0, 0] } bytes 1024 == none do
    throw <| IO.userError "incorrect eager sum comparison in a match"
  let bound ← requireOk (arms.replace test "q.used + n <= q.limit")
  unless executeFinite { wide with flags := [true] } bound 1024 == none &&
      executeFinite { flags := [false], words := [2, 1, 2, 0] } bound 1024 == some true do
    throw <| IO.userError "incorrect sum with payload"
  reject (arms.replace "0 <= q.used" "q.used + n <= q.limit")

/-- A grant and a request are bit sets. Pin both grammars against raw
bytes, then check decisions independently of the encoding. -/
private def checkWords : IO Unit := do
  -- The four tests cost 4, 3, 4, and 3 instructions. Three ANDs
  -- join them, so all decisions require exactly 17 instructions.
  let upload ← requireOk (← IO.FS.readFile "../examples/upload.shk")
  let core := "(and (not (eq.word word:1 const:0))
    (and (bits.contains word:0 word:1)
      (and (not (bits.intersects word:1 const:12)) (le word:2 const:4096))))"
  unless upload == (← requireOk core) &&
      executeFinite { words := [7, 3, 4096] } upload 17 == some true &&
      executeFinite { words := [7, 0, 4096] } upload 17 == some false &&
      executeFinite { words := [1, 3, 4096] } upload 17 == some false &&
      executeFinite { words := [7, 5, 4096] } upload 17 == some false &&
      executeFinite { words := [7, 3, 4097] } upload 17 == some false &&
      executeFinite { words := [7, 3, 4096] } upload 16 == none do
    throw <| IO.userError "incorrect upload decisions, lowering, or budget"

  let policy := fun test =>
    "struct R { grant: u64, request: u64 }
     predicate p(r: R) { require " ++ test ++ "; }
     entry p { r.grant = word:0; r.request = word:1; }"

  -- The first value past the compact range is 256 = 1 * 256 + 0.
  -- Its low byte comes first. All ten bytes cost one instruction.
  let code ← requireOk (policy "r.request <= 256")
  unless code == [83, 72, 75, 1, 2, 1, 14, 0, 0, 1, 0, 0, 0, 0, 0, 0, 11, 0] &&
      code == (← requireOk "(le word:1 const:256)") &&
      executeFinite { words := [0, 256] } code 3 == some true &&
      executeFinite { words := [0, 257] } code 3 == some false &&
      executeFinite { words := [0, 256] } code 2 == none do
    throw <| IO.userError "wrong wide literal, byte order, or budget"
  unless (← requireOk (policy "within(r.grant, 86400, r.request)")) ==
      (← requireOk "(within word:0 const:86400 word:1)") do
    throw <| IO.userError "wrong constant window width"

  -- The grant contains the empty request but never intersects it.
  -- A partial overlap must not suffice for containment in either order.
  let allBits ← requireOk (policy "contains_bits(r.grant, r.request)")
  let anyBit ← requireOk (policy "intersects_bits(r.grant, r.request)")
  unless allBits == [83, 72, 75, 1, 2, 0, 2, 1, 15, 0] &&
      anyBit == [83, 72, 75, 1, 2, 0, 2, 1, 15, 1] &&
      allBits == (← requireOk "(bits.contains word:0 word:1)") &&
      anyBit == (← requireOk "(bits.intersects word:0 word:1)") do
    throw <| IO.userError "wrong bit test selector or argument order"
  let cases : List (UInt64 × UInt64 × Bool × Bool) :=
    [(7, 0, true, false), (7, 3, true, true), (3, 7, false, true),
     (5, 3, false, true), (4, 3, false, false), (0, 0, true, false)]
  for (grant, request, contained, intersects) in cases do
    let facts : FiniteFacts := { words := [grant, request] }
    unless executeFinite facts allBits 3 == some contained &&
        executeFinite facts anyBit 3 == some intersects do
      throw <| IO.userError s!"wrong bit test for grant {grant} and request {request}"

  -- A high-bit mask distinguishes the top bit from every lower bit.
  -- The largest word must keep all 64 bits in both grammars.
  let top ← requireOk (policy "!intersects_bits(r.request, 9223372036854775808)")
  let full ← requireOk (policy "contains_bits(r.grant, 18446744073709551615)")
  let maximum := UInt64.ofNat (2^64 - 1)
  unless top == (← requireOk "(not (bits.intersects word:1 const:9223372036854775808))") &&
      full == (← requireOk "(bits.contains word:0 const:18446744073709551615)") &&
      executeFinite { words := [0, 2^63 - 1] } top 4 == some true &&
      executeFinite { words := [0, 2^63] } top 4 == some false &&
      executeFinite { words := [maximum] } full 3 == some true &&
      executeFinite { words := [maximum - 1] } full 3 == some false do
    throw <| IO.userError "lost a high bit in a mask"

  -- Whole parameters still call a helper. A bare payload is a scalar
  -- inside its own arm, even when neither argument has a field suffix.
  let helper := policy "contains_bits(r)" ++
    "predicate contains_bits(x: R) { require contains_bits(x.grant, x.request); }"
  unless (← requireOk helper) == allBits do
    throw <| IO.userError "a bit test shadowed a user predicate"
  let arm := "enum E { Mask(u64) }
    predicate p(e: E) { require match e { E::Mask(n) => intersects_bits(n, n) }; }
    entry p { e = word:0 [Mask]; e.Mask = word:1; }"
  let code ← requireOk arm
  unless executeFinite { words := [0, 1] } code 1024 == some true &&
      executeFinite { words := [0, 0] } code 1024 == some false do
    throw <| IO.userError "wrong bit test on a match payload"

  -- Changing a source type while keeping the same VM representation
  -- tests the nominal boundary. A wide literal must not widen a slot.
  let masks := policy "contains_bits(r.grant, r.request)"
  for field in ["grant", "request"] do
    reject ("struct Time(u64); " ++ masks.replace (field ++ ": u64") (field ++ ": Time"))
  reject ((masks.replace "grant: u64" "grant: bool").replace "word:0" "flag:0")
  reject ((masks.replace "request: u64" "request: id").replace "word:1" "id:0")
  reject (masks.replace "word:1" "word:256")
  for bad in ["00", "18446744073709551616", "100000000000000000000", "-1"] do
    reject (policy s!"contains_bits(r.grant, {bad})")
    reject s!"(bits.contains word:0 const:{bad})"
  for bad in ["contains_bits(r.grant)", "intersects_bits(1, 2, 3)", "contains_bits(0, n)"] do
    reject (policy bad)
  for bad in ["(bits.contains word:0)", "(bits.intersects word:0 flag:1)",
              "(bits.contains word:256 const:0)"] do
    reject bad

/-- Stress compiler work independently of the size of the VM program.
Make sure rejection is due to the intended limit, not a syntax error. -/
private def checkExpansion : IO Unit := do
  -- Each helper doubles the number of comparisons. A conjunction of
  -- n comparisons emits 4n + (n - 1) instructions. With 128 + 64 + 8 + 4
  -- leaves that is 1,019. One more fits exactly, two must fail.
  let mut sums := "struct Q { a: u64, b: u64, c: u64 }
    predicate p0(x: Q) { require x.a + x.b <= x.c; }"
  for i in [:7] do
    let call := s!"require p{i}(x);"
    sums := sums ++ s!" predicate p{i+1}(x: Q)" ++ " { " ++ call ++ call ++ " }"
  let many := sums ++ " predicate all(x: Q) {
    require p7(x); require p6(x); require p3(x); require p2(x);"
  let finish := " } entry all { x.a = word:0; x.b = word:1; x.c = word:2; }"
  unless (← requireOk (many ++ finish)).length == 4 + 2 * 1019 do
    throw <| IO.userError "unexpected sum comparison cost"
  let full := many ++ " require p0(x);"
  unless (← requireOk (full ++ finish)).length == 4 + 2 * 1024 do
    throw <| IO.userError "failed to fill the instruction budget"
  let .error e ← compareScalar (full ++ " require p0(x);" ++ finish)
    | throw <| IO.userError "unbounded sum expansion"
  unless e.contains "expanded policy exceeds 1024 instructions" do throw <| IO.userError e

  -- Each projection doubles the number of copies of T in the next
  -- type. All those copies are phantom: only one flag reaches the VM.
  let mut records := "struct Pair<A,B> { ok: bool } struct R0<T> { ok: bool }"
  let mut path := "x"
  for i in [:16] do
    records := records ++ s!" struct R{i+1}<T>" ++ " { f: R" ++ toString i ++ "<Pair<T,T>> }"
    path := path ++ ".f"
    let source := records ++ s!" predicate p(x: R{i+1}<id>)" ++ " { require " ++
      path ++ ".ok; } entry p { " ++ path ++ ".ok = flag:0; }"
    if i == 11 then discard <| requireOk source
    if i == 15 then
      let .error e ← compareScalar source | throw <| IO.userError "unbounded type expansion"
      unless e.contains "type expansion budget" do throw <| IO.userError e

  -- 512 calls with 128 arguments cost 512 * 129 units, even though
  -- 512 loads and 511 ANDs still fit the instruction budget.
  let names := String.intercalate "," ((List.range 128).map fun i => s!"r{i}: F<T>")
  let args := String.intercalate "," (List.replicate 128 "x")
  let mut defs := "struct F<T> { ok: bool } predicate wide<T>(" ++ names ++
    ") { require r0.ok; } predicate p0(x: F<id>) { require wide(" ++ args ++ "); }"
  for i in [:9] do
    let call := s!"require p{i}(x);"
    defs := defs ++ s!" predicate p{i+1}(x: F<id>)" ++ " { " ++ call ++ call ++ " }"
    let source := defs ++ s!" entry p{i+1}" ++ " { x.ok = flag:0; }"
    if i == 7 then discard <| requireOk source
    if i == 8 then
      let .error e ← compareScalar source | throw <| IO.userError "unbounded call expansion"
      unless e.contains "call expansion budget" do throw <| IO.userError e

      -- The original first-order language already accepted this wide
      -- signature without type parameters. Only generic bindings are new.
      let plain := (source.replace "<T>" "").replace "<id>" ""
      unless (← requireOk plain).length == 4 + 2 * 1023 do
        throw <| IO.userError "ordinary call expansion changed"

/-- A change to the declaration or arm order cannot silently change
the host interface. Compare both independently against a fixed program. -/
private def checkCaveat : IO Unit := do
  let source ← IO.FS.readFile "../examples/caveat.shk"
  let read := "Caveat::ReadOnly => r.is_read,"
  let expires := "Caveat::ExpiresAt(deadline) => r.now < deadline,"
  let cases := "ReadOnly,\n    ExpiresAt(Timestamp),"
  let core := "(or (and flag:0 flag:1) (and (not flag:0) (lt word:0 word:1)))"
  for program in [source, core, source.replace cases "ExpiresAt(Timestamp), ReadOnly,",
      source.replace (read ++ "\n        " ++ expires) (expires ++ read)] do
    unless (← requireOk program) == CaveatExample.bytes do
      throw <| IO.userError "caveat layout differs from the proved program"

  -- Reversing the binding list, in contrast, changes the host contract.
  -- True must now select the deadline, even with the original arm order.
  let swapped := source.replace "[ReadOnly, ExpiresAt]" "[ExpiresAt, ReadOnly]"
  unless (← requireOk swapped) == (← requireOk
      "(or (and flag:0 (lt word:0 word:1)) (and (not flag:0) flag:1))") do
    throw <| IO.userError "selector followed declaration instead of entry"

  -- A declaration change needs a new layout AND a new arm. Once the
  -- host has assigned ForJob a position, point to the missing case.
  let more := (source.replace cases (cases ++ " ForJob(id),")).replace
    "flag:0 [ReadOnly, ExpiresAt];" "word:2 [ReadOnly, ExpiresAt, ForJob]; c.ForJob = id:0;"
  match ← compareScalar more with
  | .ok _ => throw <| IO.userError "accepted a new variant with no arm"
  | .error err =>
    unless err.contains "missing variants: ForJob" do throw <| IO.userError err

  -- Mutate one part at a time. A payload is a local scalar, never a
  -- public field, a constructor, or an implicit conversion to its base.
  for (before, after) in [
      (cases, ""), (cases, "ReadOnly, ReadOnly"), (cases, cases ++ " More,"),
      ("ExpiresAt(Timestamp)", "ExpiresAt(u64)"), ("match c", "match r"),
      (read, ""), (read, read ++ read), (read, "_ => r.is_read,"),
      ("Caveat::ReadOnly", "Other::ReadOnly"), ("Caveat::ReadOnly", "Caveat::Other"),
      ("ReadOnly =>", "ReadOnly(x) =>"), ("ReadOnly =>", "ReadOnly if r.is_read =>"),
      ("(deadline)", ""), ("(deadline)", "(_)"), ("(deadline)", "(r)"),
      (read, "Caveat::ReadOnly => r.now < deadline,"),
      (read, "Caveat::ReadOnly => match c {},"),
      ("r.now < deadline", "r.now < c.ExpiresAt"), ("r.now < deadline", "!r.now < deadline"),
      ("require match", "require r.now < deadline; require match"),
      ("require match", "require Caveat::ReadOnly; require match"),
      ("::ReadOnly", ": :ReadOnly"), ("=>", "= >"),
      ("c = flag:0 [ReadOnly, ExpiresAt];", ""), ("c = flag:0", "c = flag:1"),
      ("flag:0 [", "id:0 ["), ("[ReadOnly, ExpiresAt]", "[ReadOnly, ReadOnly]"),
      ("[ReadOnly, ExpiresAt]", "[ReadOnly]"), ("[ReadOnly, ExpiresAt]", "[ReadOnly, Bad]"),
      ("c.ExpiresAt = word:1;", ""), ("word:1", "word:0"), ("word:1", "flag:2"),
      ("c.ExpiresAt =", "c.ReadOnly = word:2; c.ExpiresAt =")] do
    reject (source.replace before after)
  reject (source ++ "enum Unused { Bad(Request) }")
  reject (source ++ "enum Unused { Bad(Caveat) }")
  reject (source ++ "enum Unused { Bad(Missing) }")
  reject (source.replace expires "Caveat::ExpiresAt(r) => r.is_read,")
  reject (source.replace expires "Caveat::ExpiresAt(Request) => r.is_read,")
  reject (source.replace expires "Caveat::ExpiresAt(t) => r.now < deadline,")
  reject (source.replace "c = flag:0" "c = flag:2 [ReadOnly, ExpiresAt]; c = flag:0")

/-- Use a word for three alternatives. The helper renames the enum
and the caller negates the result, but not the selector's range test. -/
private def checkSelectors : IO Unit := do
  let source := "enum Kind { Ok(bool), For(id), Off }
    struct R { ok: bool, job: id }
    predicate choose(c: Kind, r: R) {
      require match c {
        Kind::Off => !r.ok,
        Kind::For(job) => job == r.job,
        Kind::Ok(value) => value,
      };
    }
    predicate policy(d: Kind, r: R) { require !choose(d, r); }
    entry policy {
      d = word:0 [Ok, For, Off];
      d.Ok = flag:1; d.For = id:1; r.ok = flag:0; r.job = id:0;
    }"
  let bytes ← requireOk source
  let core := "(and (le word:0 const:2)
    (not (or (or (and (eq.word word:0 const:0) flag:1)
                 (and (eq.word word:0 const:1) (eq.id id:1 id:0)))
             (and (eq.word word:0 const:2) (not flag:0)))))"
  unless bytes == (← requireOk core) do throw <| IO.userError "incorrect ordinal lowering"

  -- Both flags are true and the IDs differ. Negation admits the last
  -- two cases, but cannot admit an invalid selector, even one whose
  -- low byte looks valid. Inputs are complete, so denial is a result.
  for n in [0, 1, 2, 3, 255, 256, 257, 2^64 - 1] do
    let facts : Facts := ⟨fun _ => true, fun _ => n, fun i => ⟨List.replicate 16 i, by simp⟩⟩
    unless execute facts bytes 1024 == some (n == 1 || n == 2) do
      throw <| IO.userError s!"wrong answer for selector {n}"
  reject (source.replace "word:0" "flag:2")
  reject (source.replace "=> value," "=> choose(c, r),")
  reject (source.replace "=> value," "=> choose(value, r),")
  reject ((source.replace "c: Kind" "c: Other") ++ "enum Other { Ok(bool), For(id), Off }")

  -- A single case still requires position zero. A call in its arm
  -- passes a record; the contextual keywords remain legal names.
  let one := "enum E { A } struct enum { match: bool }
    predicate match(match: enum) { require match.match; }
    predicate p(e: E, x: enum) { require !match e { E::A => match(x) }; }
    entry p { e = word:0 [A]; x.match = flag:0; }"
  unless (← requireOk one) == (← requireOk
      "(and (le word:0 const:0) (not (and (eq.word word:0 const:0) flag:0)))") do
    throw <| IO.userError "incorrect singleton lowering"
  reject (one.replace "word:0" "flag:1")

  -- Even an unused word selector must be recognized. The inclusive
  -- upper bound of 255 keeps the guard compact even with 256 cases.
  let names := fun n => (List.range n).map (fun i => s!"V{i}")
  let wide := fun n test =>
    let order := String.intercalate "," (names n)
    "enum E {" ++ order ++ "} struct R { ok: bool }
     predicate p(e: E, r: R) { require " ++ test ++ "; }
     entry p { e = word:0 [" ++ order ++ "]; r.ok = flag:0; }"
  unless (← requireOk (wide 256 "r.ok")) == (← requireOk "(and (le word:0 const:255) flag:0)") do
    throw <| IO.userError "incorrect full-width selector bound"
  reject (wide 257 "r.ok")

  -- A word arm takes three instructions for equality, one load, and
  -- one AND. Add n - 1 ORs and four instructions for the entry guard:
  -- 6*n + 3. Folding OR left lets 170 arms fit in 1,023 instructions
  -- without keeping 170 values on the stack. One more arm cannot fit.
  let dispatch := fun n =>
    let arms := (names n).map fun key => "E::" ++ key ++ " => r.ok,"
    wide n ("match e {" ++ String.join arms ++ "}")
  unless (← requireOk (dispatch 170)).length == 4 + 2 * 1023 do
    throw <| IO.userError "incorrect wide match size"
  reject (dispatch 171)

/-- Keep two hex digits per byte, including leading zeros. Division by
16 selects the high digit and the remainder gives the low one. -/
private def hex (bytes : List UInt8) : String :=
  String.ofList <| bytes.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]

/-- Project the same grant, query, and clock sample in two ways. `facts`
supplies the Rust table columns in slot order. `decide` computes the
expected Boolean directly from the proposition on the original records.
An incorrect slot assignment can therefore disagree with the answer. -/
private def row (name : String) (g : Grant) (q : Query) (t : Sample) : String :=
  let f := Status.facts g q t
  let permitted := decide (allowed g q t)
  String.intercalate " " <|
    [name, toString permitted] ++
    (List.range 2).map (fun i => toString (f.flags i.toUInt8)) ++
    (List.range 9).map (fun i => toString (f.words i.toUInt8)) ++
    (List.range 4).map (fun i => hex (f.ids i.toUInt8).val)

/-- Write the program once, then vary the inputs. The ordinary grant
covers ticks 10 through 39, while the certificate covers Unix seconds
100 through 499. Vary each clock independently to test both boundaries. -/
private def vectors : String :=
  -- For `m = u64::MAX`, the age at tick m is one tick if the grant
  -- began at m - 1. A lifetime of three puts the endpoint at m + 2
  -- and admits that tick. A lifetime of one ends exactly at m and denies it.
  let m := 2^64 - 1
  let t := sample 10
  let edge := { grant with claimed := m - 1, lifetime := 3 }

  -- `·` marks the missing argument. `caseAt` keeps the grant and query
  -- fixed so each call supplies just the case name and sample.
  let caseAt := (row · grant query)
  String.intercalate "\n" [
    hex Status.program,
    "case allowed bound revoked reader owner subject from unix until claimed lifetime elapsed job grantJob window grantWindow",
    caseAt "admit" t,
    caseAt "unbound" { t with bound := false },
    caseAt "revoked" { t with revoked := true },
    row "owner" { grant with owner := grant.reader } query t,
    row "subject" grant { query with subject := 3 } t,
    row "job" grant { query with job := ident 0xab } t,
    caseAt "window" { t with window := ident 0xab },
    caseAt "before-cert" { t with unix := 99 },
    caseAt "cert-start" { t with unix := 100 },
    caseAt "cert-last" { t with unix := 499 },
    caseAt "cert-end" { t with unix := 500 },
    caseAt "before-grant" (sample 9),
    caseAt "grant-last" (sample 39),
    caseAt "grant-end" (sample 40),
    row "empty" { grant with lifetime := 0 } query t,
    row "past-max" edge query (sample m),
    row "exact-max" { edge with lifetime := 1 } query (sample m), ""
  ]

/-- The default mode checks the committed fixture. Only an explicit
`--write-fixtures` replaces it. Review any change to bytes or decisions. -/
def main (args : List String) : IO Unit := do
  -- Check the policies against their pinned bytes before comparing
  -- anything produced by the driver or updating the Rust test data.
  checkFrontend
  checkAssemblyLimits
  checkBytes
  checkByteSyntax
  checkQuota
  checkNarrowQuota
  checkWidths
  checkWidthTypes
  checkWidthLimits
  checkWords
  checkGenerics
  checkExpansion
  checkCaveat
  checkSelectors
  checkBindings
  let code ← checkSurface
  let grantCode ← requireOk (← IO.FS.readFile "../examples/grant.shk")
  unless grantCode == Shikaku.Grant.program do
    throw <| IO.userError "compiled grant bytes differ from the proved program"

  let path := "../rust/tests/fixtures/status.txt"
  match args with
  | ["--write-fixtures"] => IO.FS.writeFile path vectors
  | [] | ["--binaries", _, _] =>
    -- In-memory equality alone would miss a stale or truncated .shkc
    -- file. Compare both files when their paths are available.
    if let ["--binaries", grantFile, statusFile] := args then
      for (file, expected) in [(grantFile, grantCode), (statusFile, code)] do
        unless (← IO.FS.readBinFile file).toList == expected do
          throw <| IO.userError s!"{file}: driver output differs from proved bytes"

    unless (← IO.FS.readFile path) == vectors do
      throw <| IO.userError "fixture mismatch: review policy, bindings, and bytecode"
    IO.println "Core and named policies, compiler output, and ShellGuard vectors agree."
  | _ => throw <| IO.userError "usage: lake env lean --run Check.lean [--binaries GRANT STATUS | --write-fixtures]"
