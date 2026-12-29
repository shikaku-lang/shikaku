import Shikaku.Bytes

/-!
# Which byte ranges does a binary pattern describe?

In [the frame example](../../examples/frame.shk), the first split
reserves a byte at either end. Both the compiler and a reader of
untrusted bytecode must derive the same limit for the middle. Neither
can use the encoded count in the record to choose that limit.

The syntax disappears before this pass. Each side of a split is a
list of integer fields and borrowed byte spans. An address identifies
either a host input or a fresh local in the corresponding table.
-/

set_option autoImplicit false

namespace Shikaku.Pattern

/-- Integer widths are in bits. A span consumes whole bytes, including
a possible zero-length span. Discards reserve space without reading it. -/
inductive Field where
  | skip (width : Nat)
  | bind (width : Nat) (dest : UInt8)
  | literal (width : Nat) (value : UInt64)
  | discard (count : UInt64)
  | take (dest : UInt8) (count : UInt64)
  deriving DecidableEq, Repr

/-- An exact pattern consumes the whole input with its front fields. -/
inductive Rest where
  | exact
  | discard
  | bind (dest : UInt8)
  deriving DecidableEq, Repr

structure Split where
  source : UInt8
  front : List Field
  rest : Rest
  back : List Field
  deriving DecidableEq, Repr

/-- Address locals from the high end, skipping occupied positions.
Both namespaces have 256 addresses. Only the host owns input slots. -/
def fresh (used : List UInt8) : Except String UInt8 := do
  for i in [:256] do
    let slot := (255 - i).toUInt8
    unless used.contains slot do return slot
  throw "no free address for a pattern binding"

/-- `front` and `back` are byte counts for one split. The aggregate
layout records only the new locals and the two resource totals. -/
structure Layout where
  views : List (UInt8 × Bytes.Contract) := []
  words : List UInt8 := []
  steps : Nat := 0
  reads : Nat := 0
  front : Nat := 0
  back : Nat := 0
  deriving Repr, DecidableEq

/-- Reading w bits starting r bits into a byte touches the least number
of whole bytes containing r + w bits. For r = 4 and w = 64 this is nine. -/
def readCost (r w : Nat) : Nat := (r + w + 7) / 8

/-- The cursor counts bits relative to this side of a split. Reserve
reads for literals and retained integers. Skipping a field advances
the cursor without asking for the value. -/
def Check.field (state : Nat × Layout) (f : Field) : Except String (Nat × Layout) :=
  let (cursor, layout) := state
  let retain (w : Nat) := { layout with reads := layout.reads + readCost (cursor % 8) w }
  match f with
  | .skip w | .bind w _ | .literal w _ =>
    if w < 1 ∨ 64 < w then .error "expected a width of 1 through 64 bits"
    else match f with
      | .literal _ v =>
        if v.toNat < 2 ^ w then .ok (cursor + w, retain w)
        else .error "literal does not fit the pattern field"
      | .bind _ i => .ok (cursor + w, { retain w with words := i :: layout.words })
      | _ => .ok (cursor + w, layout)
  | .discard n | .take _ n =>
    if cursor % 8 ≠ 0 then .error "byte span must start at a byte boundary"
    else
      let next := match f with
        | .take i _ => { layout with views := (i, .exact n) :: layout.views }
        | _ => layout
      .ok (cursor + 8 * n.toNat, next)

/-- Process one side from low to high address. A natural number holds the
bit offset so even a full-width byte bound can safely be scaled by eight.
The entire extent must fit the source before conversion back to a word. -/
def Check.side (fields : List Field) (start : Layout) : Except String (Nat × Layout) := do
  let (cursor, layout) ← fields.foldlM field (0, start)
  if cursor % 8 ≠ 0 then .error "each side of a pattern must occupy whole bytes"
  else .ok (cursor / 8, layout)

/-- A rest consumes exactly the difference between the actual length
and the two ends. With only an upper bound, the difference of the
bounds is an upper bound as well, since the ends have fixed sizes. -/
def Split.check (s : Split) (src : Bytes.Contract) : Except String Layout := do
  let steps := 1 + s.front.length + s.back.length
  if steps > 1024 then throw "pattern exceeds 1024 instructions"
  let (p, a) ← Check.side s.front { steps }
  let (q, b) ← Check.side s.back a
  let used := p + q
  if used > src.limit.toNat then throw "pattern exceeds its input bound"
  let layout := { b with front := p, back := q }
  match s.rest with
  | .exact =>
    unless s.back.isEmpty do throw "unexpected suffix in an exact pattern"
    if let .exact n := src then
      unless used == n.toNat do throw "pattern does not cover exact input"
    return layout
  | .discard => return layout
  | .bind i =>
    let n := (src.limit.toNat - used).toUInt64
    let c := match src with
      | .exact _ => Bytes.Contract.exact n
      | .bounded _ => Bytes.Contract.bounded n
    return { layout with views := (i, c) :: layout.views }

/-- Keep the two banks separate and reject duplicates while inserting
each binding. Even two fields in one split must have distinct destinations
when they write to the same bank. -/
def Check.addView (hosts : List (UInt8 × Bytes.Contract)) (acc : Layout)
    (row : UInt8 × Bytes.Contract) : Except String Layout :=
  if acc.views.length ≥ 32 then .error "more than 32 local byte views"
  else if (acc.views.lookup row.1).isSome || (hosts.lookup row.1).isSome then
    .error "repeated pattern view address"
  else .ok { acc with views := row :: acc.views }

def Check.addWord (acc : Layout) (i : UInt8) : Except String Layout :=
  if acc.words.length ≥ 32 then .error "more than 32 local integer fields"
  else if acc.words.contains i then .error "repeated pattern word address"
  else .ok { acc with words := i :: acc.words }

/-- Derive all lengths and charges from the input contract before
installing any new addresses. A forward reference has no contract. -/
def Check.extend (hosts : List (UInt8 × Bytes.Contract)) (acc : Layout)
    (s : Split) : Except String Layout := do
  let some src := (acc.views ++ hosts).lookup s.source
    | throw "undeclared pattern source"
  let a ← s.check src
  let steps := acc.steps + a.steps
  if steps > 1024 then throw "expanded patterns exceed 1024 instructions"
  let next := { acc with steps, reads := acc.reads + a.reads }
  let withViews ← a.views.foldlM (addView hosts) next
  a.words.foldlM addWord withViews

/-- Validate each source against the preceding bindings only. A later
split cannot change earlier bindings, even when an address is unused in
the decision. The two fixed banks fit independently of input lengths. -/
def check (hosts : List (UInt8 × Bytes.Contract)) (splits : List Split) :
    Except String Layout :=
  if splits.isEmpty then .error "expected at least one binary pattern"
  else splits.foldlM (Check.extend hosts) {}

end Shikaku.Pattern
