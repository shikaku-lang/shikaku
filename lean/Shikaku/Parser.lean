import Shikaku.Surface

/-!
# Reading a Shikaku policy

Start at `parse` at the bottom of this file. The first characters select
one of two paths to a [typed expression](Core.lean).

* [status.shk](../../examples/status.shk) starts with `//`. The
  [named frontend](Surface.lean) resolves the job comparison through
  predicate parameters, field types, and entry bindings.
* [status.core.shk](../../examples/status.core.shk) starts with `;`.
  `parseCore` can read `(eq.id id:0 id:1)` directly. It checks that both
  operands are identifiers. The distinction between
  [jobs and windows](../../docs/TYPES.md#source-types-and-representations)
  has already been erased.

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
  | flag (e : Expr .flag)
  | word (e : Expr .word)
  | ident (e : Expr .ident)

/-- Each prefix length includes the colon. Advance by that many ASCII
bytes so a bad number points at the digits themselves. Only `const`
embeds a whole word; input addresses remain byte-sized. -/
private def atom (s : String) (offset : Nat) : Except String Item := do
  match s.splitOn ":" with
  | ["true"] => return .flag (.bool true)
  | ["false"] => return .flag (.bool false)
  | ["flag", i] => return .flag (.flag (← Surface.parseIndex i (offset + 5)))
  | ["word", i] => return .word (.word (← Surface.parseIndex i (offset + 5)))
  | ["id", i] => return .ident (.ident (← Surface.parseIndex i (offset + 3)))
  | ["const", n] => return .word (.lit (← Surface.parseWordLiteral n (offset + 6)))
  | _ => throw s!"byte {offset}: expected a literal, fact, or '('"

/-- A closing parenthesis reduces exactly one call. The last argument
is on top. Requiring the operator immediately below the arguments
checks arity and prevents consuming an enclosing call's operands. -/
private def close (stack : List Item) (offset : Nat) : Except String (List Item) := do
  -- For (lt word:4 word:5) we see word:5 first. Restore the original
  -- order in .lt a b so the policy asks whether the current second
  -- precedes certificate expiry. Preserve the enclosing stack s.
  match stack with
  | .flag a :: .operator "not" _ :: s => return .flag (.not a) :: s
  | .flag b :: .flag a :: .operator "and" _ :: s => return .flag (.and a b) :: s
  | .flag b :: .flag a :: .operator "or" _ :: s => return .flag (.or a b) :: s
  | .word b :: .word a :: .operator "eq.word" _ :: s => return .flag (.eqWord a b) :: s
  | .ident b :: .ident a :: .operator "eq.id" _ :: s => return .flag (.eqId a b) :: s
  | .word b :: .word a :: .operator "lt" _ :: s => return .flag (.lt a b) :: s
  | .word b :: .word a :: .operator "le" _ :: s => return .flag (.le a b) :: s
  | .word b :: .word a :: .operator "bits.contains" _ :: s =>
    return .flag (.bits .contains a b) :: s
  | .word b :: .word a :: .operator "bits.intersects" _ :: s =>
    return .flag (.bits .intersects a b) :: s
  | .word now :: .word width :: .word start :: .operator "within" _ :: s =>
    return .flag (.within start width now) :: s
  | .word c :: .word b :: .word a :: .operator "sum.eq" _ :: s =>
    return .flag (.sumCmp .eq a b c) :: s
  | .word c :: .word b :: .word a :: .operator "sum.lt" _ :: s =>
    return .flag (.sumCmp .lt a b c) :: s
  | .word c :: .word b :: .word a :: .operator "sum.le" _ :: s =>
    return .flag (.sumCmp .le a b c) :: s
  | .opening _ :: _ => throw s!"byte {offset}: expected an operator"
  | _ =>
    -- Only scan back to the operator on failure. No part of an invalid
    -- token is included in a diagnostic.
    for item in stack do
      if let .operator name pos := item then
        let args ← match name with
          | "not" => pure "flag"
          | "and" | "or" => pure "flag flag"
          | "eq.word" | "le" | "lt" | "bits.contains" | "bits.intersects" => pure "word word"
          | "eq.id" => pure "id id"
          | "within" | "sum.eq" | "sum.lt" | "sum.le" => pure "word word word"
          | _ => throw s!"byte {pos}: unknown operator"
        throw s!"byte {pos}: expected ({name} {args})"
    throw s!"byte {offset}: unexpected ')'"

end Parser
open Parser

/-- Parse exactly one Boolean expression. Each atom and operator emits
one instruction, so counting complete tokens gives the exact cost for
accepted core text. The parser stack can grow with nesting. Assembly
checks the separate limit on the VM's stack of live values. -/
def parseCore (source : String) : Except String (Expr .flag) := do
  if source.utf8ByteSize > 65536 then throw "source exceeds 65536 bytes"
  let mut stack : List Item := []
  let mut terms := 0
  let mut offset := 0
  let mut token := ""
  let mut comment := false

  -- A final newline terminates the last token even when the file ends
  -- immediately after an atom. Comments stop at either kind of line end.
  for c in source.push '\n' do
    -- Offsets start at zero and count UTF-8 bytes even in a comment.
    let pos := offset
    offset := offset + c.utf8Size
    let newline := c == '\n' || c == '\r'
    if newline then comment := false
    if comment then continue

    unless newline || c == ' ' || c == '\t' || c == ';' || c == '(' || c == ')' do
      token := token.push c
      -- The longest valid token is the six-byte const: prefix and
      -- the 20 decimal digits of the largest unsigned word.
      if token.utf8ByteSize > 26 then throw s!"byte {pos}: token too long"
      continue

    -- Flush a token before consuming its delimiter, including an adjacent
    -- parenthesis or the start of a comment.
    if !token.isEmpty then
      let start := pos - token.utf8ByteSize
      terms := terms + 1
      if terms > 1024 then throw s!"byte {start}: policy exceeds 1024 instructions"

      -- Only the token immediately after '(' names an operator. Keep
      -- that opening position for reporting a missing closing delimiter.
      match stack with
      | .opening left :: s => stack := .operator token left :: s
      | _ => stack := (← atom token start) :: stack
      token := ""

    -- An opening parenthesis must be followed by an operator.
    -- Reject consecutive openings before allocating more stack space.
    match c with
    | ';' => comment := true
    | '(' =>
      if let .opening _ :: _ := stack then throw s!"byte {pos}: expected an operator"
      stack := .opening pos :: stack
    | ')' => stack ← close stack pos
    | _ => pure ()

  -- Matching the whole stack rules out a valid prefix followed by a
  -- second policy. Any operator still on the stack awaits its ')'.
  match stack with
  | [.flag e] => return e
  | [.word _] | [.ident _] => throw "expected a Boolean policy"
  | _ =>
    for item in stack do
      match item with
      | .opening pos | .operator _ pos => throw s!"byte {pos}: missing ')'"
      | _ => pure ()
    throw "expected exactly one policy"

/-- Dispatch once using a prefix after leading whitespace. The same
semicolon ends a requirement in a named module but begins a comment in
core syntax. A parse failure stays in the selected grammar. Pass the
original text through so every byte offset still refers to the file. -/
def parse (source : String) : Except String (Expr .flag) := do
  if source.utf8ByteSize > 65536 then throw "source exceeds 65536 bytes"
  let start := source.trimAsciiStart
  if start.startsWith "struct" || start.startsWith "predicate" ||
      start.startsWith "enum" || start.startsWith "entry" || start.startsWith "//" then
    Surface.parse source
  else
    parseCore source

end Shikaku
