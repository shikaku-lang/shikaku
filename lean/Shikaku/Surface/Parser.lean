import Std

/-!
# Named policies

Keep parsing independent of declaration order. A requirement can refer to
fields or call a named predicate, but a call takes only record parameters.
There are no nested expressions to parse recursively. Each loop consumes
at least one token, so the remaining input bounds the number of iterations.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- A parameter and a single field of its record. -/
abbrev Path := String × String
/-- A field or parameter name and its declared type. -/
abbrev Named := String × String

inductive Condition where
  | flag (field : Path)
  | compare (op : String) (lhs rhs : Path)
  | chain (lo mid hi : Path)
  | within (start width now : Path)
  | call (name : String) (args : List String)

structure Clause where
  offset : Nat
  negated : Bool
  test : Condition

structure Predicate where
  params : List Named
  body : List Clause

structure Module where
  scalars : List Named := []
  records : List (String × List Named) := []
  predicates : List (String × Predicate) := []
  entry : String := ""
  bindings : List (Path × (String × UInt8)) := []

private structure Token where
  text : String
  offset : Nat

private def initial (c : Char) : Bool := c.isAlpha || c == '_'

/-- Scan ASCII tokens. UTF-8 is permitted in line comments, so advance
diagnostics by bytes even when skipping a non-ASCII character. -/
private def lex (source : String) : Except String (List Token) := do
  let mut out : Array Token := #[]
  let mut offset := 0
  let mut atom := ""
  let mut comment := false
  for c in source.push '\n' do
    let pos := offset
    offset := offset + c.utf8Size
    let newline := c == '\n' || c == '\r'
    if newline then comment := false
    if comment then continue
    if initial c || c.isDigit then
      atom := atom.push c
      if atom.utf8ByteSize > 64 then throw s!"byte {pos}: token too long"
      continue
    if !atom.isEmpty then
      out := out.push ⟨atom, pos - atom.utf8ByteSize⟩
      atom := ""
    if newline || c == ' ' || c == '\t' then continue

    -- Only adjacent punctuation forms a compound token. In particular,
    -- whitespace cannot turn two slashes into a comment.
    if let some prev := out.back? then
      if prev.offset + 1 == pos then
        if c == '/' && prev.text == "/" then
          out := out.pop
          comment := true
          continue
        if c == '=' && ["!", "<", "="].contains prev.text then
          out := out.pop.push ⟨prev.text ++ "=", prev.offset⟩
          continue
    unless "{}(),.;:!=</".toList.contains c do
      throw s!"byte {pos}: unexpected character"
    out := out.push ⟨String.singleton c, pos⟩
  return out.toList

private abbrev P := StateT (List Token) (Except String)

private def peek : P Token := do
  let t :: _ ← get | throw "unexpected end of source"
  return t

private def takeToken : P Token := do
  let t :: rest ← get | throw "unexpected end of source"
  set rest
  return t

private def accept (s : String) : P Bool := do
  if (← peek).text != s then return false
  discard takeToken
  return true

private def expect (s : String) : P Unit := do
  let t ← takeToken
  unless t.text == s do throw s!"byte {t.offset}: expected '{s}'"

private def name : P String := do
  let t ← takeToken
  unless t.text.toList.head?.any initial &&
      !["struct", "predicate", "entry", "require", "within"].contains t.text do
    throw s!"byte {t.offset}: expected a name"
  return t.text

private def path : P Path := do
  let root ← name
  expect "."
  return (root, ← name)

/-- Comma-separated lists allow one trailing comma. The delimiter belongs
to this parser so no caller can accidentally accept a prefix of a list. -/
private def separated {α : Type} (stop : String) (item : P α) : P (List α) := do
  let mut xs := []
  for _ in ← get do
    if ← accept stop then return xs.reverse
    xs := (← item) :: xs
    if ← accept stop then return xs.reverse
    expect ","
  throw s!"expected '{stop}'"

private def names (stop : String) : P (List Named) := do
  let xs ← separated stop do
    let key ← name
    expect ":"
    return (key, ← name)
  if xs.isEmpty then throw "empty field or parameter list"
  let mut seen : Std.HashSet String := {}
  for (key, _) in xs do
    if seen.contains key then throw s!"duplicate field or parameter '{key}'"
    seen := seen.insert key
  return xs

private def condition : P Condition := do
  if ← accept "within" then
    expect "("
    let start ← path
    expect ","
    let width ← path
    expect ","
    let now ← path
    expect ")"
    return .within start width now
  let root ← name
  if ← accept "(" then return .call root (← separated ")" name)
  expect "."
  let lhs := (root, ← name)
  let op := (← peek).text
  unless ["==", "!=", "<", "<="].contains op do return .flag lhs
  discard takeToken
  let rhs ← path
  if op == "<=" then
    if ← accept "<" then return .chain lhs rhs (← path)
  return .compare op lhs rhs

private def predicate : P Predicate := do
  expect "("
  let params ← names ")"
  expect "{"
  let mut body := []
  for _ in ← get do
    if ← accept "}" then
      if body.isEmpty then throw "predicate needs at least one requirement"
      return ⟨params, body.reverse⟩
    let pos := (← peek).offset
    expect "require"
    let negated ← accept "!"
    let test ← condition
    if negated then
      match test with
      | .flag _ | .call .. => pure ()
      | _ => throw s!"byte {pos}: '!' expects a flag or predicate call"
    expect ";"
    body := (Clause.mk pos negated test) :: body
  throw "unterminated predicate"

private def entryBindings : P (List (Path × (String × UInt8))) := do
  expect "{"
  let mut slots := []
  for _ in ← get do
    if ← accept "}" then return slots.reverse
    let field ← path
    expect "="
    let table ← name
    expect ":"
    let t ← takeToken
    -- Narrow only after checking the range and canonical spelling.
    let some n := t.text.toNat? | throw s!"byte {t.offset}: expected a slot"
    unless n ≤ 255 && toString n == t.text do
      throw s!"byte {t.offset}: expected decimal 0..255 without leading zeros"
    expect ";"
    slots := (field, table, n.toUInt8) :: slots
  throw "unterminated entry"

private def declarations : P Module := do
  let mut m : Module := {}
  let mut used : Std.HashSet String := {"bool", "u64", "id"}
  for _ in ← get do
    if (← get).isEmpty then break
    let t ← takeToken
    let key ← name
    if t.text == "entry" then
      unless m.entry.isEmpty do throw s!"byte {t.offset}: duplicate entry"
      m := { m with entry := key, bindings := ← entryBindings }
      continue
    if used.contains key then throw s!"byte {t.offset}: duplicate declaration '{key}'"
    used := used.insert key
    match t.text with
    | "struct" =>
      if ← accept "(" then
        let base ← name
        expect ")"
        expect ";"
        unless base == "u64" || base == "id" do
          throw s!"byte {t.offset}: expected u64 or id"
        m := { m with scalars := (key, base) :: m.scalars }
      else
        expect "{"
        m := { m with records := (key, ← names "}") :: m.records }
    | "predicate" =>
      if m.predicates.length ≥ 32 then throw "at most 32 predicates"
      m := { m with predicates := (key, ← predicate) :: m.predicates }
    | _ => throw s!"byte {t.offset}: expected struct, predicate, or entry"
  if m.entry.isEmpty then throw "missing entry"
  return m

def readModule (source : String) : Except String Module := do
  if source.utf8ByteSize > 65536 then throw "source exceeds 65536 bytes"
  let (m, []) ← declarations.run (← lex source) | throw "unexpected trailing tokens"
  return m

end Shikaku.Surface
