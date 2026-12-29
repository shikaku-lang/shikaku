import Shikaku.Binary
import Shikaku.Pattern

/-!
# Recognize the binary input before making a decision

For `01 20 24 00 91 FF`, the first split gives the second split
only `20 24 00 91`. The count starts four bits into that view and
ends four bits into the next byte. [The rule](../../examples/frame.shk)
compares its value, two, with the length of the remaining view.

All offsets are relative to the current view. Keeping the prefix and
suffix separate prevents either one from overlapping the middle.
-/

set_option autoImplicit false

namespace Shikaku.Pattern

open BinaryPatterns

/-- Recognition binds only fresh locals. A mismatch returns none to
the caller, so no partly recognized environment can reach the body. -/
structure Captures where
  views : List (UInt8 × List UInt8) := []
  words : List (UInt8 × UInt64) := []
  deriving Repr, DecidableEq

/-- Return a subview only if the parent contains the entire range.
Natural addition cannot wrap, even for bounds near the largest word. -/
def span (xs : List UInt8) (start count : Nat) : Option (List UInt8) :=
  if start + count ≤ xs.length then some ((xs.drop start).take count) else none

/-- A successful span has exactly the requested length. In particular,
taking the entire backing storage after a short view is never allowed. -/
theorem span_iff {xs ys : List UInt8} {start count : Nat} :
    span xs start count = some ys ↔
      start + count ≤ xs.length ∧ ys = (xs.drop start).take count ∧ ys.length = count := by
  unfold span
  split
  · rename_i fits
    simp only [Option.some.injEq, fits, true_and]
    constructor
    · rintro rfl
      exact ⟨rfl, by rw [List.length_take, List.length_drop]; omega⟩
    · exact fun h => h.1.symm
  · rename_i short
    simp [short]

/-- Read just the bytes intersecting the field. Dropping r high bits
from that window puts the first field bit at the head. There can be
at most seven spare bits at the other end. -/
def extract (xs : List UInt8) (pos width : Nat) : Option UInt64 := do
  guard (1 ≤ width ∧ width ≤ 64)
  let r := pos % 8
  let window ← span xs (pos / 8) (readCost r width)
  let bits := ((octets window).drop r).take width
  return (value bits).toUInt64

/-- The byte window fits precisely when all bits are available.
Its size includes both partially used ends, so it can reach nine. -/
theorem window_bounds (pos width n : Nat) (limit : width ≤ 64) :
    (pos / 8 + readCost (pos % 8) width ≤ n ↔ pos + width ≤ 8 * n) ∧
    readCost (pos % 8) width ≤ 9 := by
  unfold readCost
  omega

/-- Both the bounded evaluator and the whole-bit specification are
parameterized by a view, a bit offset, and a field width. -/
abbrev Reader := List UInt8 → Nat → Nat → Option UInt64

/-- Process one field on a single side of the split. Steps in the
cursor count bits, even for a span measured in whole bytes. -/
private def capture (read : Reader) (xs : List UInt8) (pos : Nat) (acc : Captures) :
    Field → Option (Nat × Captures)
  | .skip w => some (pos + w, acc)
  | .bind w i => do
    let v ← read xs pos w
    return (pos + w, { acc with words := (i, v) :: acc.words })
  | .literal w expected => do
    guard ((← read xs pos w) = expected)
    return (pos + w, acc)
  | .discard n => some (pos + 8 * n.toNat, acc)
  | .take i n => do
    let bytes ← span xs (pos / 8) n.toNat
    return (pos + 8 * n.toNat, { acc with views := (i, bytes) :: acc.views })

/-- Only a complete traversal of the chosen side can succeed.
The layout check has already established alignment of every span. -/
private def captureAll (read : Reader) (xs : List UInt8) (acc : Captures) (fields : List Field) :
    Option Captures := do
  let (pos, result) ← fields.foldlM (fun (off, c) f => capture read xs off c f) (0, acc)
  guard (pos = 8 * xs.length)
  return result

/-- Checking against the actual length turns exact consumption into
a length equality. With a rest, the cut theorem fixes all three parts.
Look up the source before introducing any of the new bindings. -/
private def recognizeOne (read : Reader) (xs : List (List UInt8)) (acc : Captures) (s : Split) :
    Option Captures := do
  let input ← acc.views.lookup s.source <|> xs[s.source.toNat]?
  guard (input.length < 2^64)
  let a ← (s.check (.exact input.length.toUInt64)).toOption
  let (front, mid, back) ← cut a.front a.back input
  let first ← captureAll read front acc s.front
  let next := match s.rest with
    | .bind i => { first with views := (i, mid) :: first.views }
    | _ => first
  captureAll read back next s.back

/-- The compiler collects every expanded split in order, including
those inside inactive arms. A failed split short-circuits recognition
before any scalar decision can be evaluated or negated. -/
def recognizeWith (read : Reader) (splits : List Split) (xs : List (List UInt8)) : Option Captures :=
  splits.foldlM (recognizeOne read xs) {}

/-- The executable recognizer needs at most nine bytes per field. -/
def recognize := recognizeWith extract

end Shikaku.Pattern
