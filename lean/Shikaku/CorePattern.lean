import Shikaku.Pattern
import Shikaku.Surface.Parser

/-!
# Resolve the local names of a core split

In [the frame](../../examples/frame.core.shk), `view:0` is the
middle of `bytes:0`. A split pushes a lexical scope for its body.
Leaving that scope frees source names, while the program keeps
distinct temporary addresses for every split it must recognize.

A bounded pass over the tokens collects host word addresses first.
This prevents a late `word:255` from aliasing an early `bits:0`.
-/

set_option autoImplicit false

namespace Shikaku.Parser

abbrev Token := String × Nat

/-- Natural names are written using the core word literal grammar.
The checked address is independent of the chosen source name. -/
structure Scope where
  words : List (UInt64 × UInt8) := []
  views : List (UInt64 × UInt8) := []

/-- Only the name map is restored at the end of a body. All other
reservations apply to the entire program, including sibling scopes. -/
structure Bindings where
  scope : Scope := {}
  words : List UInt8 := []
  widths : List (UInt8 × Nat) := []
  views : List (UInt8 × Bytes.Contract) := []
  splits : List Pattern.Split := []
  steps : Nat := 0

private abbrev Result := Except String

/-- Tokens retain byte offsets. Neither a comment nor an adjacent
delimiter can form part of an address. The source size limit is
checked by the caller before allocating the token list. -/
def tokenize (source : String) : Result (List Token) := do
  let mut out := []
  let mut offset := 0
  let mut token := ""
  let mut comment := false
  for c in source.push '\n' do
    let pos := offset
    offset := offset + c.utf8Size
    let newline := c == '\n' || c == '\r'
    if newline then comment := false
    if comment then continue
    unless newline || c == ' ' || c == '\t' || c == ';' || c == '(' || c == ')' do
      token := token.push c
      if token.utf8ByteSize > 26 then throw s!"byte {pos}: token too long"
      continue
    if !token.isEmpty then
      out := (token, pos - token.utf8ByteSize) :: out
      token := ""
    if c == ';' then comment := true
    if c == '(' || c == ')' then out := (String.singleton c, pos) :: out
  return out.reverse

def hostWords (tokens : List Token) : Result (List UInt8) := do
  let mut used := []
  for (t, pos) in tokens do
    if let ["word", i] := t.splitOn ":" then
      let slot ← Surface.parseIndex i (pos + 5)
      unless used.contains slot do used := slot :: used
  return used

/-- Require the expected namespace before parsing the decimal part,
so a host address and a bound number are never interchangeable. -/
private def number (kind : String) (t : Token) : Result UInt64 := do
  if let [key, n] := t.1.splitOn ":" then
    if key == kind then return ← Surface.parseWordLiteral n (t.2 + kind.length + 1)
  throw s!"byte {t.2}: expected {kind}:n"

def localSlot (scope : Scope) (word : Bool) (t : Token) : Result UInt8 := do
  let index ← number (if word then "bits" else "view") t
  let slots := if word then scope.words else scope.views
  let some i := slots.lookup index | throw s!"byte {t.2}: unbound local {t.1}"
  return i

private def bindView (hosts : List (UInt8 × Bytes.Contract)) (t : Token) (b : Bindings) :
    Result (UInt8 × Bindings) := do
  let index ← number "view" t
  if (b.scope.views.lookup index).isSome then throw s!"byte {t.2}: repeated view binder"
  if b.views.length ≥ 32 then throw "more than 32 local byte views"
  let i ← Pattern.fresh ((hosts ++ b.views).map Prod.fst)
  let scope := { b.scope with views := (index, i) :: b.scope.views }
  -- Reserve an address now. The split check supplies its actual
  -- contract before any body can read it.
  return (i, { b with scope, views := (i, .exact 0) :: b.views })

private def integer (t w : Token) (b : Bindings) : Result (Pattern.Field × Bindings) := do
  let width := (← number "const" w).toNat
  unless 1 ≤ width && width ≤ 64 do throw "expected a width of 1 through 64 bits"
  if t.1 == "_" then return (.skip width, b)
  if t.1.startsWith "const:" then return (.literal width (← number "const" t), b)
  let index ← number "bits" t
  if (b.scope.words.lookup index).isSome then throw s!"byte {t.2}: repeated integer binder"
  if b.widths.length ≥ 32 then throw "more than 32 local integer fields"
  let i ← Pattern.fresh b.words
  let scope := { b.scope with words := (index, i) :: b.scope.words }
  return (.bind width i, { b with scope, words := i :: b.words, widths := (i, width) :: b.widths })

/-- Every field has a fixed token count. A list need never consume
more fields than the entire VM instruction allowance. -/
private def fields (hosts : List (UInt8 × Bytes.Contract)) (tokens : List Token) (start : Bindings) :
    Result (List Pattern.Field × List Token × Bindings) := do
  let ("(", _) :: input := tokens | throw "expected a field list"
  let mut rest := input
  let mut b := start
  let mut out := []
  for _ in [:1025] do
    match rest with
    | (")", _) :: tail => return (out.reverse, tail, b)
    | ("(", _) :: ("take", _) :: name :: count :: (")", _) :: tail =>
      let n ← number "const" count
      if name.1 == "_" then
        out := .discard n :: out
      else
        let (i, next) ← bindView hosts name b
        b := next
        out := .take i n :: out
      rest := tail
    | ("(", _) :: name :: width :: (")", _) :: tail =>
      let (f, next) ← integer name width b
      b := next
      out := f :: out
      rest := tail
    | _ => throw "expected a field or end of field list"
  throw "pattern exceeds 1024 instructions"

/-- Parse exactly the three operands before the Boolean body. The
caller retains its own scope until the matching closing parenthesis. -/
def splitHeader (hosts : List (UInt8 × Bytes.Contract)) (tokens : List Token) (b : Bindings) :
    Result (List Token × Bindings) := do
  let t :: tokens := tokens | throw "expected a split source"
  let (src, contract) ← if let ["bytes", i] := t.1.splitOn ":" then do
    let slot ← Surface.parseIndex i (t.2 + 6)
    let some c := hosts.lookup slot | throw "undeclared host byte slot"
    pure (slot, c)
  else do
    let slot ← localSlot b.scope false t
    let some c := b.views.lookup slot | throw "unbound view"
    pure (slot, c)
  let (front, rest, a) ← fields hosts tokens b
  let (middle, back, tail, next) ← match rest with
    | ("end", _) :: tail => pure (Pattern.Rest.exact, [], tail, a)
    | ("(", _) :: ("rest", _) :: name :: more => do
      let (middle, temp) ← if name.1 == "_" then pure (Pattern.Rest.discard, a)
        else do
          let (i, temp) ← bindView hosts name a
          pure (Pattern.Rest.bind i, temp)
      let (back, (")", _) :: tail, next) ← fields hosts more temp | throw "expected end of rest"
      pure (middle, back, tail, next)
    | _ => throw "expected end or (rest binder (...))"
  let s : Pattern.Split := ⟨src, front, middle, back⟩
  let layout ← s.check contract
  let steps := b.steps + layout.steps
  if steps > 1024 then throw "expanded patterns exceed 1024 instructions"
  return (tail, { next with splits := s :: b.splits, views := layout.views ++ b.views, steps })

end Shikaku.Parser
