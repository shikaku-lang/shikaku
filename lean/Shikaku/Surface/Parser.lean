import Std

/-!
# Reading a named policy

Consider two lines from [status.shk](../../../examples/status.shk).

```text
    require matches(grant, request, facts);
```

```text
    require q.job == g.job;
```

The second line occurs inside `matches`. How can `q` refer to `request`
when the caller appears before the declaration of `matches`? We save the
call and comparison as data. Once `readModule` has seen the whole file,
[`bind` and `resolve`](../Surface.lean) can put the two lines together.

Follow the [named grammar](../../../docs/GRAMMAR.md#named-policies) from
`declarations` down to `condition`. A call takes only parameter names, and
each comparison operand is a field path. Neither needs another condition
parser, even when one predicate calls many others.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- A parameter and a single field of its record, e.g. `("q", "job")`. -/
abbrev Path := String × String

/-- A field or parameter name and its declared type. -/
abbrev Named := String × String

/-- The alternatives after `require`, like variants of a Rust enum.
`compare` still carries the spelling `"=="`. Only the type checker
can tell whether to compare two words or two identifiers. -/
inductive Condition where
  | flag (field : Path)
  | compare (op : String) (lhs rhs : Path)
  | chain (lo mid hi : Path)
  | within (start width now : Path)
  | call (name : String) (args : List String)

/-- Keep a leading `!` separate from the test so expansion can negate
an entire call. `offset` is the zero-based byte position of `require`,
retained for errors discovered much later while expanding the body. -/
structure Clause where
  offset : Nat
  negated : Bool
  test : Condition

/-- Parameter order determines argument binding. Requirement order
determines the order in which the compiler will emit the checks. -/
structure Predicate where
  params : List Named
  body : List Clause

/-- Declarations indexed by name, plus the selected entry predicate
and its assignments from field paths to table names and slot numbers.
Names can still be unresolved, and two paths might claim the same slot. -/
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

  -- The synthetic newline flushes a final name or number at EOF. Save
  -- the delimiter's starting byte so we can recover the atom's start
  -- by subtracting its byte length, even after a UTF-8 comment.
  for c in source.push '\n' do
    let pos := offset
    offset := offset + c.utf8Size
    let newline := c == '\n' || c == '\r'
    if newline then comment := false
    if comment then continue

    -- Keep a run such as a slot number in one piece. The consumer
    -- decides whether the token must be a name or a decimal number.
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

/-- Read `P α` as a function from remaining tokens to either an error
string or a pair of an `α` and the unused suffix. In a `do` block,
`←` propagates errors like Rust's `?` and threads that suffix through
the next parser. `peek` leaves it alone and `takeToken` advances it. -/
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

  -- The loop ranges over a snapshot. The actual cursor lives in P.
  -- Each continuing iteration consumes at least a comma, so the initial
  -- token count suffices. Prepend in constant time and reverse once.
  for _ in ← get do
    -- A delimiter here closes an empty list or follows a trailing comma.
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
  -- The built-in window test takes three fields. An ordinary predicate
  -- call takes whole records, so recognize the reserved word first.
  if ← accept "within" then
    expect "("
    let start ← path
    expect ","
    let width ← path
    expect ","
    let now ← path
    expect ")"
    return .within start width now

  -- After a name, '(' selects a call. A dot starts a field, which
  -- already forms a complete condition if no comparison follows it.
  let root ← name
  if ← accept "(" then return .call root (← separated ")" name)
  expect "."
  let lhs := (root, ← name)
  let op := (← peek).text
  unless ["==", "!=", "<", "<="].contains op do return .flag lhs

  -- Only the half-open interval can extend a binary comparison.
  -- Keep the middle operand once until all three types are known.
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

    -- Check the shape after parsing the whole condition. This keeps
    -- leading '!' unambiguous without a precedence rule for comparisons.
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

    -- Conversion to UInt8 wraps modulo 256. Check the natural number
    -- first, then round-trip its spelling to reject leading zeros.
    let some n := t.text.toNat? | throw s!"byte {t.offset}: expected a slot"
    unless n ≤ 255 && toString n == t.text do
      throw s!"byte {t.offset}: expected decimal 0..255 without leading zeros"
    expect ";"
    slots := (field, table, n.toUInt8) :: slots
  throw "unterminated entry"

private def declarations : P Module := do
  let mut m : Module := {}

  -- Types and predicates share a namespace. The entry refers to an
  -- existing or future predicate, so its name can appear twice.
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

/-- Parse one complete named file, counting even skipped comments toward
the 65,536-byte limit. Success means we have declarations and one entry.
Continue with [`Surface.parse`](../Surface.lean) for the checks that need
other declarations, including argument counts and slot types. -/
def readModule (source : String) : Except String Module := do
  if source.utf8ByteSize > 65536 then throw "source exceeds 65536 bytes"
  let (m, []) ← declarations.run (← lex source) | throw "unexpected trailing tokens"
  return m

end Shikaku.Surface
