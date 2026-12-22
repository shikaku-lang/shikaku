import Shikaku

/-!
# Text compiler checks and cross-language vectors

Does the file you compiled actually contain the bytes that Lean proved
correct? `checkSurface` compiles [status.shk](../examples/status.shk) and
[status.core.shk](../examples/status.core.shk) and compares both results
with the literal in [Status.lean](Shikaku/Status.lean). `--binaries` also
reads back the files written by the [command line driver](Main.lean).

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

/-- Keep a compiler error visible when a positive example fails. -/
private def requireOk (source : String) : IO (List UInt8) := do
  match compileSource source with
  | .error e => throw <| IO.userError e
  | .ok bytes => return bytes

/-- Negative tests require rejection, independently of diagnostic wording. -/
private def reject (source : String) : IO Unit := do
  if let .ok _ := compileSource source then
    throw <| IO.userError s!"unexpectedly compiled: {source.take 70}"

/-- Wrap `true` in `count` copies of a prefix, closing each parenthesis.
Choosing `(not ` or `(and true ` lets us stress different limits. -/
private def nested (op : String) (count : Nat) : String :=
  String.join (List.replicate count op) ++ "true" ++ String.ofList (List.replicate count ')')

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
  -- uses 512 loads and 511 ANDs. A tenth level exceeds the v0.1 limit.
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
  -- Check both policies against their pinned bytes before comparing
  -- anything produced by the driver or updating the Rust test data.
  checkFrontend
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
