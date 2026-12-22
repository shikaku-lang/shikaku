import Shikaku

/-!
# Text compiler checks and cross-language vectors

Only `--write-fixtures` updates the checked-in file. The default mode
compares it with the typed program, the compiler, and ShellGuard.allowed.
Use independent examples for the latter, not results from the Rust VM.
-/

set_option autoImplicit false

open Shikaku ShellGuard ShellGuard.Examples

private def requireOk (source : String) : IO (List UInt8) := do
  match compileSource source with
  | .error e => throw <| IO.userError e
  | .ok bytes => return bytes

private def reject (source : String) : IO Unit := do
  if let .ok _ := compileSource source then
    throw <| IO.userError s!"unexpectedly compiled: {source.take 70}"

private def nested (op : String) (count : Nat) : String :=
  String.join (List.replicate count op) ++ "true" ++ String.ofList (List.replicate count ')')

private def checkFrontend : IO Unit := do
  for bad in ["", "; comment", "true false", "flag:256", "flag:", "flag:01",
              "word:0", "id:0", "(and true)", "(and true false true)", "(not true",
              "((not true))", "(or true word:1)", "(lt id:0 id:1)", "(eq.id word:0 id:0)",
              "(within word:0 word:1)", "(not const:1)", "true)", "(call true)", "flag:１"] do
    reject bad

  -- Check ordering, comments, and the encodings absent from the status policy.
  let small ← requireOk "(or false; ignored\r\n(and true(lt const:1\tword:255)))"
  unless small == [83, 72, 75, 1, 0, 0, 0, 1, 4, 1, 2, 255, 10, 0, 6, 0, 7, 0] do
    throw <| IO.userError "incorrect literal, connective, or comparison encoding"

  -- Unary nesting increases instruction count but not operand depth;
  -- right-nested conjunctions keep every left operand live.
  let maxText := "true;" ++ String.ofList (List.replicate 65531 'x')
  discard <| requireOk maxText
  reject (maxText ++ "x")
  discard <| requireOk (nested "(not " 1023)
  reject (nested "(not " 1024)
  discard <| requireOk (nested "(and true " 31)
  reject (nested "(and true " 32)

private def hex (bytes : List UInt8) : String :=
  String.ofList <| bytes.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]

/-- Each row spells out the exact inputs supplied to the Rust tables.
The oracle uses the independent proposition, not the interpreter. -/
private def row (name : String) (g : Grant) (q : Query) (t : Sample) : String :=
  let f := Status.facts g q t
  let permitted := decide (allowed g q t)
  String.intercalate " " <|
    [name, toString permitted] ++
    (List.range 2).map (fun i => toString (f.flags i.toUInt8)) ++
    (List.range 9).map (fun i => toString (f.words i.toUInt8)) ++
    (List.range 4).map (fun i => hex (f.ids i.toUInt8).val)

private def vectors : String :=
  let m := 2^64 - 1
  let t := sample 10
  let edge := { grant with claimed := m - 1, lifetime := 3 }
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

def main (args : List String) : IO Unit := do
  checkFrontend
  let grantCode ← requireOk (← IO.FS.readFile "../examples/grant.shikaku")
  unless grantCode == Shikaku.Grant.program do
    throw <| IO.userError "compiled grant bytes differ from the proved program"
  let code ← requireOk (← IO.FS.readFile "../examples/status.shikaku")
  unless code == Status.program do
    throw <| IO.userError "compiled status bytes differ from the proved program"
  let path := "../rust/tests/fixtures/status.txt"
  match args with
  | ["--write-fixtures"] => IO.FS.writeFile path vectors
  | [] | ["--binaries", _, _] =>
    if let ["--binaries", grantFile, statusFile] := args then
      for (file, expected) in [(grantFile, grantCode), (statusFile, code)] do
        unless (← IO.FS.readBinFile file).toList == expected do
          throw <| IO.userError s!"{file}: driver output differs from proved bytes"
    unless (← IO.FS.readFile path) == vectors do
      throw <| IO.userError "fixture mismatch: review policy, bindings, and bytecode"
    IO.println "Parser limits, both programs, and ShellGuard vectors agree."
  | _ => throw <| IO.userError "usage: lake env lean --run Check.lean [--binaries GRANT STATUS | --write-fixtures]"
