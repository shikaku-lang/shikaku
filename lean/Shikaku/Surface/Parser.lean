import Std
import Shikaku.Core
import Shikaku.Surface.TypeExpr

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
the [frontend](../Surface.lean) can put the two lines together.

In [the lease example](../../../examples/lease.shk), `Lease<T>` refers
to the enclosing predicate's parameter `T`. We know that binding as
soon as we read the predicate header. We keep `Lease` as a named type
application for later resolution, even if its declaration comes first.

Follow the [named grammar](../../../docs/GRAMMAR.md#named-policies) from
`declarations` down to `condition`. A call passes whole parameters
and byte views. A view can come from a field or a binary pattern.
An arm such as `Caveat::ExpiresAt(t) => r.now < t` compares a field
with a local scalar. Arms contain ordinary conditions, so reading a
match never requires recursively parsing another match.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- A path keeps its root separate so a call can rename `x` without
changing `resource.id`. Dots never occur inside a name, so joining the
remaining components is unambiguous. A bare binder has an empty suffix. -/
abbrev Path := String × String

/-- A field or parameter name and its declared type. -/
abbrev Named := String × TypeExpr

/-- Use one ordered list for substitution, and a subset for positions
that accept numbers. A type and a constant cannot share a name. -/
structure Parameters where
  keys : List String := []
  constants : List String := []

/-- The order of the generic parameters fixes how concrete arguments
substitute into the fields, including fields of nested record types. -/
structure Record where
  generics : Parameters
  fields : List Named

/-- An operand is a path, a byte length, or a decimal word. A sum is never
itself an operand, so the syntax cannot demand a word for its result. -/
inductive Operand where
  | path (p : Path)
  | len (p : Path)
  | lit (n : UInt64)

/-- The alternatives in a simple requirement or a match arm.
`compare` still carries the spelling `"=="`. Only the type checker
can tell whether to compare two words or two identifiers. -/
inductive Condition where
  | flag (field : Path)
  | compare (op : String) (lhs rhs : Path)
  | compareLit (op : String) (literalFirst : Bool) (field : Path) (value : UInt64)
  | compareLen (op : String) (a b : Operand)
  | bytesEqual (a b : Path)
  | chain (lo mid hi : Path)
  | sumCmp (op : SumCmp) (negated : Bool) (a b c : Operand)
  | bits (op : BitTest) (a b : Operand)
  | within (start width now : Path)
  | withinLit (start : Path) (width : UInt64) (now : Path)
  | call (name : String) (args : List Path)

/-- A helper and a built-in can share a name. Distinguish them by the
arguments after resolving their types. A call on two borrowed views
tests equality, while two scalar operands can select a bit test.
Calls on whole records and enums keep their original meaning. -/
def Condition.resolve {M : Type → Type} [Monad M] (kind : Path → M String)
    (test : Condition) : M Condition := do
  let .call key [a, b] := test | return test
  if key == "bytes_equal" then
    if (← kind a) == "bytes" && (← kind b) == "bytes" then return .bytesEqual a b
  if key == "contains_bits" || key == "intersects_bits" then
    if (← kind a) == "word" || (← kind b) == "word" then
      return .bits (if key == "contains_bits" then .contains else .intersects) (.path a) (.path b)
  return test

/-- Keep every pattern, even duplicates, until the checker knows the
scrutinee's type. Only the arm's condition can use its optional binder. -/
structure Arm where
  owner : String
  variant : String
  binder : Option String
  negated : Bool
  test : Condition

/-- A match can be a requirement but cannot occur inside an arm. -/
inductive Requirement where
  | test (value : Condition)
  | alternatives (items : List (Bool × Condition))
  | cases (param : String) (arms : List Arm)

/-- Keep a leading `!` separate from the test so expansion can negate
an entire call. `offset` is the zero-based byte position of `require`,
retained for errors discovered much later while expanding the body. -/
structure Clause where
  offset : Nat
  negated : Bool
  test : Requirement

/-- Both pattern spellings produce the same fields. In a slice
pattern the implicit integer type is `uint<8>`. A binder named `_`
accounts for its full width without adding a local. -/
inductive Piece where
  | bind (key : String) (ty : TypeExpr)
  | literal (n : UInt64) (ty : TypeExpr)
  | rest (key : String)

/-- Resolve the source before introducing any names on the left.
Keeping the pieces in source order also fixes local slot assignment. -/
structure Binding where
  offset : Nat
  pieces : List Piece
  source : Path

/-- Parameter order determines argument binding. Requirement order
determines the order in which the compiler will emit the checks. -/
structure Predicate where
  generics : Parameters
  params : List Named
  bindings : List Binding
  body : List Clause

/-- Declarations indexed by name, plus the selected entry predicate
and its assignments from field paths to table names and slot numbers.
Names can still be unresolved, and two paths might claim the same slot. -/
structure Module where
  scalars : List (String × TypeExpr) := []
  records : List (String × Record) := []
  enums : List (String × List (String × Option TypeExpr)) := []
  predicates : List (String × Predicate) := []
  entry : String := ""
  bindings : List (Path × (String × UInt8)) := []
  selectors : List (String × (String × UInt8 × List String)) := []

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
      -- A second dot starts the range token. Only an immediately
      -- adjacent '=' can extend the rest token to a length range.
      if prev.text == ".." && prev.offset + 2 == pos && c == '=' then
        out := out.pop.push ⟨"..=", prev.offset⟩
        continue
      if prev.offset + 1 == pos then
        if c == '/' && prev.text == "/" then
          out := out.pop
          comment := true
          continue
        if (c == '.' && prev.text == ".") ||
            (c == '=' && ["!", "<", "="].contains prev.text) ||
            (c == '>' && prev.text == "=") || (c == ':' && prev.text == ":") ||
            (c == '|' && prev.text == "|") then
          out := out.pop.push ⟨prev.text.push c, prev.offset⟩
          continue
    -- Adjacent '>' tokens close successive applications, as in
    -- Lease<Lease<JobId>>. Only '=>' combines them with another token.
    unless "{}[](),.;:!=<>/|+@".toList.contains c do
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

private def afterRoot (root : String) : P Path := do
  -- One projection per enclosing record suffices to reach a leaf.
  -- The parameter itself does not count as a projection.
  let mut parts := []
  for _ in [:32] do
    unless ← accept "." do break
    parts := (← name) :: parts
  if (← peek).text == "." then throw "field path exceeds 32 projections"
  return (root, String.intercalate "." parts.reverse)

private def path : P Path := do afterRoot (← name)

/-- Comma-separated lists allow one trailing comma. The delimiter belongs
to this parser so no caller can accidentally accept a prefix of a list. -/
private def separated {α : Type} (stop : String) (item : P α)
    (limit : Option Nat := none) : P (List α) := do
  let mut xs := []

  -- The loop ranges over a snapshot. The actual cursor lives in P.
  -- Each continuing iteration consumes at least a comma, so the initial
  -- token count suffices. Prepend in constant time and reverse once.
  for _ in ← get do
    -- A delimiter here closes an empty list or follows a trailing comma.
    if ← accept stop then return xs.reverse
    -- Check before parsing a possible subtree. At the limit, a trailing
    -- comma is still legal because the delimiter test came first.
    if let some n := limit then
      if xs.length == n then throw s!"at most {n} type parameters or arguments"
    xs := (← item) :: xs
    if ← accept stop then return xs.reverse
    expect ","
  throw s!"expected '{stop}'"

/-- Declarations and applications agree on the shape of their lists:
omit the brackets for arity zero, otherwise supply at least one item. -/
private def angles {α : Type} (item : P α) : P (List α) := do
  unless ← accept "<" do return []
  let xs ← separated ">" item (some 32)
  if xs.isEmpty then throw "empty type parameter or argument list"
  return xs

/-- Both grammars admit exactly the decimal spellings of unsigned words.
Since 2^64 - 1 has 20 digits, reject longer tokens before parsing a Nat.
Check the range before conversion can wrap, and round-trip the spelling
to exclude leading zeros. -/
def parseWordLiteral (s : String) (offset : Nat) : Except String UInt64 := do
  if s.utf8ByteSize ≤ 20 then
    if let some n := s.toNat? then
      if n < 2^64 && toString n == s then return n.toUInt64
  throw s!"byte {offset}: expected a decimal u64 without leading zeros"

private def wordValue : P UInt64 := do
  let t ← takeToken
  liftM (parseWordLiteral t.text t.offset)

private def startsNumber : P Bool := do
  return (← peek).text.toList.head?.any Char.isDigit

/-- Keep `const` contextual: `Foo<const>` may still name a type
parameter. A second name introduces an explicit constant binder. -/
private def typeParameters : P Parameters := do
  let params ← angles do
    let first ← name
    if first == "const" && (← peek).text.toList.head?.any initial then
      let key ← name
      expect ":"
      expect "nat"
      return (key, true)
    return (first, false)
  let keys := params.map Prod.fst
  unless keys.Nodup do throw "duplicate generic parameter"
  return ⟨keys, (params.filter Prod.snd).map Prod.fst⟩

/-- Normalize aliases before inferring arguments. In particular, a
callee can infer `N = 8` by matching `uint<N>` against `u8`. -/
private def aliasWidth : String → Option Nat
  | "u8" => some 8
  | "u16" => some 16
  | "u32" => some 32
  | "u64" => some 64
  | _ => none

def builtin (key : String) : Bool :=
  ["bool", "uint", "id"].contains key || (aliasWidth key).isSome

/-- A scalar width is one leaf, whether spelled `u64` or `uint<64>`.
Read its constant without recursing into a type expression. This
keeps the old depth limit and excludes nested widths like `uint<u8>`. -/
private def readWidth (params : List String) : P TypeExpr := do
  expect "<"
  let arg ← if ← startsNumber then pure (TypeExpr.num (← wordValue).toNat)
    else do
      let key ← name
      unless params.contains key do throw s!"expected a constant width, got '{key}'"
      pure (.var key)
  discard <| accept ","
  expect ">"
  return .app "uint" [arg]

/-- After '[', read one octet type and one bound. The first zero
in `[u8; 0]` is already a complete bound unless followed by `..=`.
Keep the constructor separate from the bound so that ordinary type
inference distinguishes exact zero from bounded zero. -/
private def byteType (params : List String) : P TypeExpr := do
  unless ← accept "u8" do
    expect "uint"
    expect "<"
    expect "8"
    expect ">"
  expect ";"
  let bound : P TypeExpr := do
    if ← startsNumber then return .num (← wordValue).toNat
    let key ← name
    unless params.contains key do throw s!"unknown byte length '{key}'"
    return .var key
  let first ← bound
  if ← accept "..=" then
    unless first == TypeExpr.num 0 do throw "byte length range must start at zero"
    let limit ← bound
    expect "]"
    return .app "[u8;0..=]" [limit]
  expect "]"
  return .app "[u8;]" [first]

/-- Each recursive call consumes one level of the type depth budget.
We know the enclosing parameters now. The schema pass checks whether
a positional argument must be a type or a number, even for forward
references. A decimal is always a leaf, never a constructor. -/
private def readType (params : List String) : Nat → P TypeExpr
  | 0 => throw "type expression exceeds 32 levels"
  | depth + 1 => do
    if ← accept "[" then return ← byteType params
    if ← startsNumber then return .num (← wordValue).toNat
    let key ← name
    if params.contains key then
      if (← peek).text == "<" then throw s!"cannot apply type parameter '{key}'"
      return .var key
    if let some n := aliasWidth key then return .app "uint" [.num n]
    if key == "uint" then return ← readWidth params
    return .app key (← angles (readType params depth))

private def names (stop : String) (typeParams : List String) : P (List Named) := do
  let xs ← separated stop do
    let key ← name
    expect ":"
    return (key, ← readType typeParams 32)
  if xs.isEmpty then throw "empty field or parameter list"
  let mut seen : Std.HashSet String := {}
  for (key, _) in xs do
    if seen.contains key then throw s!"duplicate field or parameter '{key}'"
    seen := seen.insert key
  return xs

/-- Only a pattern can introduce a local payload binder. -/
private def payload : P (Option String) := do
  unless ← accept "(" do return none
  let key ← name
  expect ")"
  return some key

private def variants : P (List (String × Option TypeExpr)) := do
  expect "{"
  let xs ← separated "}" do
    let key ← name
    unless ← accept "(" do return (key, none)
    let ty ← readType [] 32
    expect ")"
    return (key, some ty)
  if xs.isEmpty then throw "enum needs at least one variant"
  let mut seen : Std.HashSet String := {}
  for (key, _) in xs do
    if seen.contains key then throw s!"duplicate variant '{key}'"
    seen := seen.insert key
  return xs

/-- Slot indices still occupy one operand byte. Reject long tokens
before conversion and check the range before narrowing to a byte. -/
def parseIndex (s : String) (offset : Nat) : Except String UInt8 := do
  if s.utf8ByteSize ≤ 3 then
    if let some n := s.toNat? then
      if n ≤ 255 && toString n == s then return n.toUInt8
  throw s!"byte {offset}: expected decimal 0..255 without leading zeros"

private def operand (allowCall : Bool := false) : P Operand := do
  if ← startsNumber then return .lit (← wordValue)
  -- A length can be a term in a sum or comparison. At the start of
  -- a condition, a standalone len(r) can still call a user predicate.
  -- Restore the cursor for that case, including multi-argument calls.
  let start ← get
  if let callee :: paren :: _ := start then
    if callee.text == "len" && paren.text == "(" then
      discard takeToken
      discard takeToken
      let p ← path
      discard <| accept ","
      if ← accept ")" then
        if !allowCall || ["+", "==", "!=", "<", "<="].contains (← peek).text then
          return .len p
      set start
  return .path (← path)

/-- The instruction always compares `a + b` with `c`. Equality is
symmetric. For a sum on the right, `c < a + b` excludes `a + b <= c`,
and `c <= a + b` excludes `a + b < c`. Negate the Boolean result
instead of adjusting an endpoint that might already be maximal. -/
private def sumComparison (op : Token) (sumFirst : Bool) (a b c : Operand) : P Condition := do
  match op.text, sumFirst with
  | "==", _ => return .sumCmp .eq false a b c
  | "!=", _ => return .sumCmp .eq true a b c
  | "<", true => return .sumCmp .lt false a b c
  | "<=", true => return .sumCmp .le false a b c
  | "<", false => return .sumCmp .le true a b c
  | "<=", false => return .sumCmp .lt true a b c
  | _, _ => throw s!"byte {op.offset}: expected a comparison"

/-- A literal selects a scalar bit test immediately. With paths
alone, wait for `Condition.resolve` to distinguish words from views. -/
private def call (key : String) : P Condition := do
  unless key == "contains_bits" || key == "intersects_bits" do
    return .call key (← separated ")" path)
  let args ← separated ")" (operand false)
  let parameter : Operand → Option Path
    | .path p => some p
    | _ => none
  if let some names := args.mapM parameter then return .call key names
  let [a, b] := args | throw s!"'{key}' requires two scalar operands"
  return .bits (if key == "contains_bits" then .contains else .intersects) a b

private def condition : P Condition := do
  -- The reserved window test takes three scalars and permits a
  -- literal in the middle. Recognize this argument list separately.
  if ← accept "within" then
    expect "("
    let start ← path
    expect ","
    -- The policy may fix the window width independently of host facts.
    if ← startsNumber then
      let width ← wordValue
      expect ","
      let now ← path
      expect ")"
      return .withinLit start width now
    let width ← path
    expect ","
    let now ← path
    expect ")"
    return .within start width now

  -- Only a bare name can introduce a call. Otherwise read at most
  -- one plus, before or after the comparison, with no recursion.
  let lhs ← operand true
  if let .path (key, "") := lhs then
    if ← accept "(" then return ← call key
  if ← accept "+" then
    let second ← operand
    let op ← takeToken
    return ← sumComparison op true lhs second (← operand)

  let op ← peek
  unless ["==", "!=", "<", "<="].contains op.text do
    let .path p := lhs | throw s!"byte {op.offset}: expected a comparison"
    return .flag p
  discard takeToken
  let rhs ← operand
  if ← accept "+" then return ← sumComparison op false rhs (← operand) lhs

  -- Without a sum, a literal still needs a path to supply its type.
  -- Only a comparison between paths can start a half-open interval.
  match lhs, rhs with
  | .path a, .path b =>
    if op.text == "<=" then
      if ← accept "<" then return .chain a b (← path)
    return .compare op.text a b
  | .lit n, .path p => return .compareLit op.text true p n
  | .path p, .lit n => return .compareLit op.text false p n
  | .lit _, .lit _ => throw s!"byte {op.offset}: expected a path in a binary comparison"
  | .len _, _ | _, .len _ => return .compareLen op.text lhs rhs

/-- Check the shape after parsing the whole condition. This keeps
leading '!' unambiguous without a precedence rule for comparisons. -/
private def simple (negated : Bool) : P Condition := do
  let start ← peek
  let test ← condition
  if negated then
    match test with
    | .flag _ | .call .. | .bits .. | .bytesEqual .. => pure ()
    | _ => throw s!"byte {start.offset}: '!' expects a flag or predicate call"
  return test

private def arm : P Arm := do
  let owner ← name
  expect "::"
  let variant ← name
  let binder ← payload
  if binder == some "_" then throw "wildcard payload patterns are not supported"
  expect "=>"
  let negated ← accept "!"
  return ⟨owner, variant, binder, negated, ← simple negated⟩

private def requirement (negated : Bool) : P Requirement := do
  -- Only a name immediately following the token 'match' starts a
  -- scrutinee. Preserve calls to match(r) and fields like match.ok.
  if let first :: arg :: _ ← get then
    if first.text == "match" && arg.text.toList.head?.any initial then
      discard takeToken
      let param ← name
      expect "{"
      return .cases param (← separated "}" arm)
  return .test (← simple negated)

/-- The annotation names a width or an exact span. A variable-length
piece uses the rest marker, so two dynamic boundaries can never compete. -/
private def piece (params : Parameters) (bits : Bool) : P Piece := do
  if ← accept ".." then return .rest "_"
  let value ← if ← startsNumber then some <$> wordValue else pure none
  let key ← if value.isNone then name else pure "_"
  if value.isNone then
    if ← accept "@" then
      expect ".."
      return .rest key

  let byte := TypeExpr.app "uint" [.num 8]
  let ty ← if ← accept ":" then readType params.constants 32 else do
    if bits then throw "bit fields need an explicit unsigned type"
    pure byte
  match ty with
  | .app "[u8;]" [_] =>
    if value.isSome then throw "expected a binder for a fixed byte span"
  | .app "uint" [_] =>
    unless bits || ty == byte do throw "slice integers must be u8"
  | _ => throw "expected an unsigned integer or an exact byte span"
  if let some n := value then return .literal n ty
  return .bind key ty

/-- In `let bits [...] = bits;` only the first `bits` introduces a
pattern. Everywhere outside this statement both names remain ordinary. -/
private def binding (params : Parameters) : P Binding := do
  let pos := (← takeToken).offset
  let bits ← accept "bits"
  expect "["
  let fields ← separated "]" (piece params bits)
  expect "="
  let source ← path
  expect ";"
  return ⟨pos, fields, source⟩

private def predicate : P Predicate := do
  let typeParams ← typeParameters
  expect "("
  let params ← names ")" typeParams.keys
  expect "{"
  let mut bindings := []
  for _ in ← get do
    unless (← peek).text == "let" do break
    bindings := (← binding typeParams) :: bindings
  let mut body := []
  for _ in ← get do
    if ← accept "}" then
      if body.isEmpty then throw "predicate needs at least one requirement"
      return ⟨typeParams, params, bindings.reverse, body.reverse⟩
    let pos := (← peek).offset
    expect "require"
    let negated ← accept "!"
    let test ← requirement negated
    if ← accept "||" then
      -- Each '!' belongs to just one alternative. A match remains a
      -- whole requirement. A helper can name it for use in a choice.
      let .test first := test | throw s!"byte {pos}: expected a condition before '||'"
      let mut items := [(negated, first)]
      for _ in ← get do
        let deny ← accept "!"
        let item ← simple deny
        items := (deny, item) :: items
        unless ← accept "||" do break
      expect ";"
      body := (Clause.mk pos false (.alternatives items.reverse)) :: body
    else
      expect ";"
      body := (Clause.mk pos negated test) :: body
  throw "unterminated predicate"

private def entryBindings (m : Module) : P Module := do
  expect "{"
  let mut slots := []
  let mut selectors := []
  for _ in ← get do
    if ← accept "}" then
      return { m with bindings := slots.reverse, selectors := selectors.reverse }
    let field ← path
    expect "="
    let table ← name
    expect ":"
    let t ← takeToken
    let index ← liftM (parseIndex t.text t.offset)

    -- A whole enum binding fixes the order of the selector values,
    -- independently of declaration order. Its payloads are individual
    -- bindings like c.ExpiresAt = word:1, just like record fields.
    if field.2.isEmpty then
      expect "["
      let order ← separated "]" name
      if order.isEmpty then throw "empty selector order"
      selectors := (field.1, table, index, order) :: selectors
    else
      slots := (field, table, index) :: slots
    expect ";"
  throw "unterminated entry"

private def declarations : P Module := do
  let mut m : Module := {}

  -- Types and predicates share a namespace. The entry refers to an
  -- existing or future predicate, so its name can appear twice.
  let mut used : Std.HashSet String := {}
  for _ in ← get do
    if (← get).isEmpty then break
    let t ← takeToken
    let key ← name
    if t.text == "entry" then
      unless m.entry.isEmpty do throw s!"byte {t.offset}: duplicate entry"
      m ← entryBindings { m with entry := key }
      continue
    if builtin key then throw s!"byte {t.offset}: '{key}' is a built-in type; rename the declaration"
    if used.contains key then throw s!"byte {t.offset}: duplicate declaration '{key}'"
    used := used.insert key
    match t.text with
    | "struct" =>
      if ← accept "(" then
        let base ← readType [] 32
        expect ")"
        expect ";"
        m := { m with scalars := (key, base) :: m.scalars }
      else
        let typeParams ← typeParameters
        expect "{"
        let fields ← names "}" typeParams.keys
        m := { m with records := (key, ⟨typeParams, fields⟩) :: m.records }
    | "enum" => m := { m with enums := (key, ← variants) :: m.enums }
    | "predicate" =>
      if m.predicates.length ≥ 32 then throw "at most 32 predicates"
      m := { m with predicates := (key, ← predicate) :: m.predicates }
    | _ => throw s!"byte {t.offset}: expected struct, enum, predicate, or entry"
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
