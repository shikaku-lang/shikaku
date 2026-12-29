import Shikaku.Surface
import Shikaku.CorePattern

/-!
# Reading a Shikaku policy

Start at `parse` at the bottom of this file. Both grammars produce a
[plan](Surface/Plan.lean) that can become a [scalar tree](Core.lean)
when the policy needs no byte inputs.

* [status.shk](../../examples/status.shk) starts with `//`. The
  [named frontend](Surface.lean) resolves the job comparison through
  predicate parameters, field types, and entry bindings.
* [status.core.shk](../../examples/status.core.shk) starts with `;`.
  `parseCore` can read `(eq.id id:0 id:1)` directly. It checks that both
  operands are identifiers. The distinction between
  [jobs and windows](../../docs/TYPES.md#source-types-and-representations)
  has already been erased.
* [fingerprint.core.shk](../../examples/fingerprint.core.shk) declares
  the lengths of two byte slots. `parseProgram` returns these obligations
  alongside the expression for the [byte compiler](ByteCompile.lean).

The [core grammar](../../docs/GRAMMAR.md#core-expressions) allows nested
calls. We keep unfinished calls on an explicit stack and scan once from
left to right, so nesting in the text never nests parser calls.
-/

set_option autoImplicit false

namespace Shikaku
namespace Parser

/-- A parser stack holds syntax. A VM stack later holds values. For
example, `id:0` pushes a tree describing a load here. No facts are needed
until execution. `opening` and `operator` mark unfinished calls. -/
private inductive Item where
  | opening (offset : Nat)
  | operator (name : String) (offset : Nat)
  | flag (e : Surface.Plan)
  | word (e : Surface.WordTerm)
  | ident (e : Expr .ident)
  | bytes (slot : UInt8)

/-- Each prefix length includes the colon. Advance by that many ASCII
bytes so a bad number points at the digits themselves. Only `const`
embeds a whole word; input addresses remain byte-sized. -/
private def atom (s : String) (offset : Nat) : Except String Item := do
  match s.splitOn ":" with
  | ["true"] => return .flag (.scalar (.bool true))
  | ["false"] => return .flag (.scalar (.bool false))
  | ["flag", i] => return .flag (.scalar (.flag (← Surface.parseIndex i (offset + 5))))
  | ["word", i] => return .word (.scalar (.word (← Surface.parseIndex i (offset + 5))))
  | ["id", i] => return .ident (.ident (← Surface.parseIndex i (offset + 3)))
  | ["bytes", i] => return .bytes (← Surface.parseIndex i (offset + 6))
  | ["const", n] => return .word (.scalar (.lit (← Surface.parseWordLiteral n (offset + 6))))
  | _ => throw s!"byte {offset}: expected a literal, fact, or '('"

/-- A declaration occupies the entire parser stack. In particular,
`(exact bytes:0 const:32)` cannot appear as an operand or after the
decision. Only a literal can fix a bound before invocation. -/
private def declaration : List Item → Option (UInt8 × Bytes.Contract)
  | [.word (.scalar (.lit n)), .bytes i, .operator "exact" _] => some (i, .exact n)
  | [.word (.scalar (.lit n)), .bytes i, .operator "bounded" _] => some (i, .bounded n)
  | _ => none

/-- Narrow integer fields carry their widths through both spellings.
Literal comparisons must fit even under negation. A sum comparison,
on the other hand, always compares mathematical sums of whole words. -/
private def checkWidths (widths : List (UInt8 × Nat)) (stack : List Item) : Except String Unit := do
  let .word (.scalar right) :: .word (.scalar left) :: .operator op pos :: _ := stack
    | return ()
  let bitTest := op == "bits.contains" || op == "bits.intersects"
  unless bitTest || op == "eq.word" || op == "lt" || op == "le" do return ()
  match left, right with
  | .word i, .lit v | .lit v, .word i =>
    if let some w := widths.lookup i then
      if v.toNat ≥ 2 ^ w then throw s!"byte {pos}: literal exceeds field width"
  | .word i, .word j =>
    if bitTest && (widths.lookup i).getD 64 != (widths.lookup j).getD 64 then
      throw s!"byte {pos}: bit test operands must have the same width"
  | _, _ => return ()

/-- A closing parenthesis reduces exactly one call. The last argument
is on top. Requiring the operator immediately below the arguments
checks arity and prevents consuming an enclosing call's operands. -/
private def close (stack : List Item) (offset : Nat) (contracts : List (UInt8 × Bytes.Contract)) :
    Except String (List Item) := do
  -- The two operations below are the only consumers of byte inputs.
  -- Resolve every slot here so a missing declaration fails even under
  -- negation or on the right of a disjunction.
  let requireSlot (i : UInt8) : Except String Unit := do
    unless (contracts.lookup i).isSome do throw s!"byte {offset}: undeclared bytes:{i}"

  -- For (lt word:4 word:5) we see word:5 first. Restore the original
  -- order in .lt a b so the policy asks whether the current second
  -- precedes certificate expiry. Preserve the enclosing stack s.
  match stack with
  | .flag a :: .operator "split" _ :: s => return .flag a :: s
  | .flag a :: .operator "not" _ :: s => return .flag (.neg a) :: s
  | .flag b :: .flag a :: .operator "and" _ :: s => return .flag (.block a [b]) :: s
  | .flag b :: .flag a :: .operator "or" _ :: s => return .flag (.either a b) :: s
  | .ident b :: .ident a :: .operator "eq.id" _ :: s => return .flag (.scalar (.eqId a b)) :: s
  | .bytes i :: .operator "len" _ :: s =>
    requireSlot i
    return .word (.len i) :: s
  | .bytes j :: .bytes i :: .operator "eq.bytes" _ :: s =>
    requireSlot i
    requireSlot j
    return .flag (.bytesEqual i j) :: s

  -- RFC 0002 admits lengths on either side of a comparison and in
  -- every position of a sum. Bits and windows still need scalar terms.
  | .word b :: .word a :: .operator "eq.word" _ :: s => return .flag (.compare .eq a b) :: s
  | .word b :: .word a :: .operator "lt" _ :: s => return .flag (.compare .lt a b) :: s
  | .word b :: .word a :: .operator "le" _ :: s => return .flag (.compare .le a b) :: s
  | .word c :: .word b :: .word a :: .operator "sum.eq" _ :: s =>
    return .flag (.sum .eq a b c) :: s
  | .word c :: .word b :: .word a :: .operator "sum.lt" _ :: s =>
    return .flag (.sum .lt a b c) :: s
  | .word c :: .word b :: .word a :: .operator "sum.le" _ :: s =>
    return .flag (.sum .le a b c) :: s
  | .word (.scalar b) :: .word (.scalar a) :: .operator "bits.contains" _ :: s =>
    return .flag (.scalar (.bits .contains a b)) :: s
  | .word (.scalar b) :: .word (.scalar a) :: .operator "bits.intersects" _ :: s =>
    return .flag (.scalar (.bits .intersects a b)) :: s
  | .word (.scalar now) :: .word (.scalar width) :: .word (.scalar start) :: .operator "within" _ :: s =>
    return .flag (.scalar (.within start width now)) :: s
  | .opening _ :: _ => throw s!"byte {offset}: expected an operator"
  | _ =>
    -- Only scan back to the operator on failure. No part of an invalid
    -- token is included in a diagnostic.
    for item in stack do
      if let .operator name pos := item then
        let args ← match name with
          | "not" | "split" => pure "flag"
          | "and" | "or" => pure "flag flag"
          | "eq.word" | "le" | "lt" | "bits.contains" | "bits.intersects" => pure "word word"
          | "eq.id" => pure "id id"
          | "len" => pure "bytes"
          | "eq.bytes" => pure "bytes bytes"
          | "exact" | "bounded" => throw s!"byte {pos}: expected a leading ({name} bytes:i const:n)"
          | "within" | "sum.eq" | "sum.lt" | "sum.le" => pure "word word word"
          | _ => throw s!"byte {pos}: unknown operator"
        throw s!"byte {pos}: expected ({name} {args})"
    throw s!"byte {offset}: unexpected ')'"

/-- Parse one token stream with an explicit stack, even for nested
splits. A header consumes a flat sequence of fields and installs a
scope until exactly one Boolean body has been read. Its obligations
stay in the global list when restoring the enclosing names. -/
def parseProgram (source : String) :
    Except String (List (UInt8 × Bytes.Contract) × Surface.Plan × List Pattern.Split) := do
  if source.utf8ByteSize > 65536 then throw "source exceeds 65536 bytes"
  let input ← tokenize source
  let mut tokens := input
  let mut stack : List Item := []
  let mut contracts : List (UInt8 × Bytes.Contract) := []
  let mut binds : Bindings := { words := ← hostWords input }
  let mut scopes : List Scope := []
  let mut terms := 0

  -- Each iteration consumes at least one token. Neither nesting nor
  -- adversarial field counts can make the reader revisit a subtree.
  for _ in [:input.length] do
    let (t, pos) :: tail := tokens | break
    tokens := tail
    if t == "(" then
      if let .opening _ :: _ := stack then throw s!"byte {pos}: expected an operator"
      stack := .opening pos :: stack
    else if t == ")" then
      if let some (i, contract) := declaration stack then
        if (contracts.lookup i).isSome then throw s!"byte {pos}: duplicate bytes:{i}"
        contracts := (i, contract) :: contracts
        stack := []
        terms := 0
      else
        if let .flag _ :: .operator "split" _ :: _ := stack then
          let outer :: more := scopes | throw "missing split scope"
          binds := { binds with scope := outer }
          scopes := more
        checkWidths binds.widths stack
        stack ← close stack pos (binds.views ++ contracts)
    else
      match stack with
      | .opening left :: s =>
        if t == "split" then
          scopes := binds.scope :: scopes
          let (after, next) ← splitHeader contracts tokens binds
          tokens := after
          binds := next
        else terms := terms + 1
        stack := .operator t left :: s
      | _ =>
        -- A local address may be used only through its lexical name.
        -- In particular bytes:255 cannot reach a view:0 mapped there.
        terms := terms + 1
        if t.startsWith "bits:" then
          let i ← localSlot binds.scope true (t, pos)
          stack := .word (.scalar (.word i)) :: stack
        else if t.startsWith "view:" then
          let i ← localSlot binds.scope false (t, pos)
          stack := .bytes i :: stack
        else
          let item ← atom t pos
          if let .bytes i := item then
            if (binds.views.lookup i).isSome then throw s!"byte {pos}: undeclared bytes:{i}"
          stack := item :: stack
      if terms + binds.steps > 1024 then throw s!"byte {pos}: policy exceeds 1024 instructions"

  match stack with
  | [.flag e] =>
    let hosts := contracts.mergeSort fun a b => a.1 <= b.1
    return (hosts, e, binds.splits.reverse)
  | [.word _] | [.ident _] | [.bytes _] => throw "expected a Boolean policy"
  | _ =>
    for item in stack do
      match item with
      | .opening pos | .operator _ pos => throw s!"byte {pos}: missing ')'"
      | _ => pure ()
    throw "expected exactly one policy"

/-- Existing consumers of the plain decision plan cannot express a
recognition error. Reject patterns rather than losing these checks. -/
def parsePlan (source : String) : Except String (List (UInt8 × Bytes.Contract) × Surface.Plan) := do
  let (contracts, body, splits) ← parseProgram source
  unless splits.isEmpty do throw "binary patterns require the pattern compiler"
  return (contracts, body)

end Parser

/-- Scalar compilation must reject even an unused contract. Dropping
it would allow a missing input to reach the decision. -/
def parseCore (source : String) : Except String (Expr .flag) := do
  let (contracts, body, splits) ← Parser.parseProgram source
  unless contracts.isEmpty && splits.isEmpty do throw "byte contracts require the byte input format"
  body.scalarPolicy

/-- Dispatch once using a prefix after leading whitespace. The same
semicolon ends a requirement in a named module but begins a comment in
core syntax. A parse failure stays in the selected grammar. Pass the
original text through so every byte offset still refers to the file. -/
def Parser.isNamed (source : String) : Bool :=
  let start := source.trimAsciiStart
  start.startsWith "struct" || start.startsWith "predicate" ||
    start.startsWith "enum" || start.startsWith "entry" || start.startsWith "//"

/-- Parse a policy for the scalar compiler. -/
def parse (source : String) : Except String (Expr .flag) := do
  if source.utf8ByteSize > 65536 then throw "source exceeds 65536 bytes"
  if Parser.isNamed source then Surface.parse source else parseCore source

end Shikaku
