import Shikaku.Surface.Parser

/-!
# How much room is left after a pattern?

In [the frame policy](../../../examples/frame.shk), the two markers
reserve one byte each. A frame of at most 259 bytes therefore lends
at most 257 bytes to the next pattern. This module computes that type
before looking at any concrete calls or byte slots.

A generic helper can also reserve a length named by a constant parameter.
For example, an exact span of N bytes fits an input of N bytes even
when N is zero, but a single byte does not always fit. Keep the
contributions of distinct parameters separate until checking the bound.
-/

set_option autoImplicit false

namespace Shikaku.Surface

private abbrev Result := Except String

/-- Both byte constructors can occur as a helper's outer type.
Unlike a record argument they pass a single borrowed view. -/
def TypeExpr.isByteView : TypeExpr → Bool
  | .app "[u8;]" [_] | .app "[u8;0..=]" [_] => true
  | _ => false

/-- Before alignment, the constant and each coefficient are in bits.
After dividing by eight they are in bytes. Lean naturals keep the
intermediate sum exact even if the input bound is a full u64. -/
private structure Extent where
  fixed : Nat := 0
  terms : List (String × Nat) := []

private def Extent.add (e : Extent) (key : String) (units : Nat) : Extent :=
  let total := (e.terms.lookup key).getD 0 + units
  { e with terms := (key, total) :: e.terms.filter (fun x => x.1 != key) }

/-- The parameters vary independently. Incrementing any one by one
changes the bit offset by its coefficient, so each coefficient and
the fixed part must be multiples of eight at every byte boundary. -/
private def Extent.aligned (e : Extent) : Result Unit := do
  unless e.fixed % 8 == 0 && e.terms.all (fun t => t.2 % 8 == 0) do
    throw "expected byte alignment for every substitution"

/-- A whole input bound is a literal or a parameter. For a rest view
keep the original bound and all bytes already reserved at either end.
The private tag cannot occur in an identifier. Sorting makes equal
lengths compare equal when two calls reserve the same terms in a
different order. No arithmetic enters the source or wire format. -/
private def difference (base : TypeExpr) (used : Extent) : TypeExpr :=
  if used.fixed == 0 && used.terms.isEmpty then base
  else
    let terms := used.terms.mergeSort fun a b => a.1 <= b.1
    .app "[rest]" (base :: .num used.fixed :: terms.map fun (k, n) => .app k [.num n])

private def parts : TypeExpr → Result (TypeExpr × Extent)
  | .app "[rest]" (base :: .num n :: terms) => do
    let coeffs ← terms.mapM fun term => do
      let .app key [.num count] := term | throw "invalid byte length term"
      pure (key, count)
    return (base, ⟨n, coeffs⟩)
  | a@(.num _) | a@(.var _) => pure (a, {})
  | _ => throw "expected a constant byte length"

/-- A width parameter may be 1 through 64. Every other length ranges
from 0 through the largest u64. After cancelling the source parameter,
all remaining subtracted terms are independent of the source. The
minimum remaining length occurs at its least bound and largest cost. -/
private def limits (widths : List String) (base : TypeExpr) (used : Extent) :
    Result (Nat × Nat) := do
  let range := fun k => if widths.contains k then (1, 64) else (0, 2^64 - 1)
  let (lo, hi) ← match base with
    | .num n => pure (n, n)
    | .var key => pure (range key)
    | _ => throw "invalid byte length"
  let mut small := used.fixed
  let mut large := used.fixed
  for (key, n) in used.terms do
    let (a, b) := range key
    small := small + n * a
    large := large + n * b
  if large > lo then throw "pattern exceeds its input bound for some substitution"
  return (lo - large, hi - small)

/-- A generic call might infer a bit width from a borrowed byte
length. The entire range must fit, even when the only actual caller
happens to provide a small input. -/
def checkWidthArgument (widths : List String) (arg : TypeExpr) : Result Unit := do
  let (base, used) ← parts arg
  let (lo, hi) ← limits widths base used
  unless 1 ≤ lo && hi ≤ 64 do throw "inferred bit width outside 1 through 64"

/-- Combine both fixed ends with any outer reservations. Cancel a
matching variable once: N - N is always zero, even if N is unknown.
All remaining subtractions are guarded by the worst-case check above. -/
private def Extent.remainder (e : Extent) (widths : List String) (bound : TypeExpr) :
    Result TypeExpr := do
  e.aligned
  let (source, outer) ← parts bound
  let mut used := { outer with fixed := outer.fixed + e.fixed / 8 }
  for (k, bits) in e.terms do
    used := used.add k (bits / 8)

  let mut base := source
  if let .var key := source then
    if let some n := used.terms.lookup key then
      base := .num 0
      used := { used with terms := used.terms.filter (fun t => t.1 != key) }
      if n > 1 then used := used.add key (n - 1)

  let (lo, hi) ← limits widths base used
  if lo == hi then return .num lo
  if let .num n := base then
    return difference (.num (n - used.fixed)) { used with fixed := 0 }
  return difference base used

/-- Process a binding before bringing its locals into scope. Every
fixed byte span must start on a byte boundary. A rest has two sides,
so check alignment at the rest and again at the end of the list. -/
def Binding.types (b : Binding) (widths : List String) (ty : TypeExpr) : Result (List Named) := do
  let .app kind [bound] := ty | throw "expected a byte view"
  unless kind == "[u8;]" || kind == "[u8;0..=]" do throw "expected a byte view"
  let mut fields := []
  let mut rest := none
  let mut e : Extent := {}
  for piece in b.pieces do
    match piece with
    | .rest key =>
      e.aligned
      if rest.isSome then throw "at most one rest per pattern"
      rest := some key
    | .literal _ field | .bind _ field =>
      if let .bind key _ := piece then
        if key != "_" then fields := (key, field) :: fields
      match field with
      | .app "uint" [width] =>
        -- A literal at a variable width must fit the narrowest
        -- allowed width, just as in an ordinary comparison.
        let n ← match width with
          | .num n => pure n
          | .var _ => pure 1
          | _ => throw "expected a bit width"
        unless 1 ≤ n && n ≤ 64 do throw "expected a bit width from 1 through 64"
        if let .literal value _ := piece then
          unless value.toNat < 2^n do throw s!"literal {value} does not fit {field}"
        if let .var key := width then e := e.add key 1
        else e := { e with fixed := e.fixed + n }
      | .app "[u8;]" [count] =>
        e.aligned
        match count with
        | .num n => e := { e with fixed := e.fixed + 8 * n }
        | .var key => e := e.add key 8
        | _ => throw "expected a byte length"
      | _ => throw "invalid binary field"

  -- A bounded input may be shorter than its limit. Without a rest
  -- the actual length must equal the fixed size at recognition time.
  let left ← e.remainder widths bound
  if let some key := rest then
    if key != "_" then fields := (key, .app kind [left]) :: fields
  else if kind == "[u8;]" && left != .num 0 then
    throw "pattern does not cover its exact input for every substitution"
  return fields

end Shikaku.Surface
