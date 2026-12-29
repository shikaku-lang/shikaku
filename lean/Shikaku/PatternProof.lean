import Shikaku.ByteFrontend
import Shikaku.Surface.Plan

/-!
# Does the bounded reader see exactly the bits in the source pattern?

For a byte count straddling two nibbles, [the reader](PatternEval.lean)
selects two bytes. At width 64 it may need nine. The specification
below instead expands the entire input and takes the requested bits.
This proof justifies using a small window even at the end of a view.
-/

set_option autoImplicit false

namespace Shikaku.Pattern

open BinaryPatterns

/-- Splitting the bytes at a valid boundary has the same effect as
splitting the expanded bits at eight times that offset. -/
private theorem split_octets (xs : List UInt8) (i : Nat) (fits : i ≤ xs.length) :
    octets (xs.take i) = (octets xs).take (8 * i) ∧
    octets (xs.drop i) = (octets xs).drop (8 * i) := by
  have joined : octets xs = octets (xs.take i) ++ octets (xs.drop i) := by
    unfold octets
    rw [← List.flatMap_append, List.take_append_drop]
  have length : (octets (xs.take i)).length = 8 * i := by
    rw [octets_length, List.length_take, Nat.min_eq_left fits]
  rw [joined, ← length, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

/-- At a legal width, reading fails exactly on short input. Every
success yields the full unsigned field, without any modular reduction. -/
theorem extract_spec (xs : List UInt8) (pos w : Nat) (width : 1 ≤ w ∧ w ≤ 64) :
    (extract xs pos w).map UInt64.toNat =
      if pos + w ≤ 8 * xs.length then
        some (value (((octets xs).drop pos).take w))
      else none := by
  -- Move from the bit-level length test to the exact byte interval
  -- the implementation asks for. A short view produces no value.
  have bounds := (window_bounds pos w xs.length width.2).1
  by_cases enough : pos + w ≤ 8 * xs.length
  · have fits := bounds.mpr enough
    have outer := (split_octets xs (pos / 8) (by omega)).2
    have inner := (split_octets (xs.drop (pos / 8)) (readCost (pos % 8) w)
      (by rw [List.length_drop]; omega)).1

    -- After the two byte cuts remove r leading bits and retain only w.
    -- The rounded-up window covers every remaining bit of the field.
    have covered : w ≤ 8 * readCost (pos % 8) w - pos % 8 := by
      unfold readCost
      omega
    have start : 8 * (pos / 8) + pos % 8 = pos := by omega
    have same : ((octets ((xs.drop (pos / 8)).take (readCost (pos % 8) w))).drop
        (pos % 8)).take w = ((octets xs).drop pos).take w := by
      rw [inner, outer, List.drop_take, List.take_take, Nat.min_eq_left covered,
        List.drop_drop, start]

    -- The model's reconstruction lemma bounds the value by 2^w.
    -- That also establishes representability for the full word case.
    have len : (((octets xs).drop pos).take w).length = w := by
      rw [List.length_take, List.length_drop, octets_length, Nat.min_eq_left (by omega)]
    have fit := (BinaryPatterns.roundtrip (((octets xs).drop pos).take w)).1
    rw [len] at fit
    have small := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide : 0 < 2) width.2)
    simp [extract, span, fits, width, guard, enough, same, Nat.mod_eq_of_lt small]
  · have short := mt bounds.mp enough
    simp [extract, span, short, width, guard, enough]

/-- Substituting fields before evaluation and installing them as local
words for the decision give the same result. This holds even when the
input tables have different padding in the temporary positions. -/
theorem substitute_eval (words : List (UInt8 × UInt64)) (f : Facts) {t : Ty} (e : Expr t) :
    (Surface.substitute words e).eval f =
      e.eval { f with words := fun i =>
        match words.lookup i with
        | some v => v.toNat
        | none => f.words i } := by
  -- Each operator consumes the same child values. Only the word case
  -- needs to distinguish a host load from a recognized binding.
  induction e <;> simp only [Surface.substitute, Expr.eval, *]
  case word i => cases words.lookup i <;> rfl
  case eqId a b _ _ => cases a; cases b; rfl

/-- The specification has no byte offset arithmetic. Take exactly
the bits required by the type from the entire current view. -/
def modelExtract (xs : List UInt8) (pos w : Nat) : Option UInt64 :=
  if 1 ≤ w ∧ w ≤ 64 ∧ pos + w ≤ 8 * xs.length then
    some (value (((octets xs).drop pos).take w)).toUInt64
  else none

/-- Replacing every read by its specification preserves the entire
environment, including nested borrows, or the same failed match.
The two recognizers share only the traversal and the layout rules. -/
theorem recognize_eq : recognize = recognizeWith modelExtract := by
  have same : extract = modelExtract := by
    funext xs pos w
    by_cases width : 1 ≤ w ∧ w ≤ 64
    · have spec := congrArg (Option.map UInt64.ofNat) (extract_spec xs pos w width)
      cases h : extract xs pos w <;> by_cases fits : pos + w ≤ 8 * xs.length <;>
        simp [h, modelExtract, width, fits] at spec ⊢ <;> assumption
    · simp [extract, modelExtract, guard, width, ← and_assoc]
  exact congrArg recognizeWith same

/-- The emitted file validates, preserves all the source bindings
as read by the bit model, and runs the original decision instructions
with the inferred contracts. The outcome includes admission errors. -/
def Implements (p : Bytes.Program) (splits : List Split) (bytes : List UInt8) : Prop :=
  ∃ v layout body, validate bytes = some v ∧ check p.contracts splits = .ok layout ∧
    Bytes.validate (Bytes.Program.mk ((p.contracts ++ layout.views).mergeSort
      (fun a b => a.1 <= b.1)) p.code).encode = some body ∧
    (∀ xs, recognize v.splits xs = recognizeWith modelExtract splits xs) ∧
    ∀ f xs steps pairs reads, v.evaluate f xs steps pairs reads =
      reference p.contracts splits layout body f xs steps pairs reads

/-- Whichever syntax produced the split list, assembly preserves the
bindings computed from the source bits and the result of the original
decision stream. Host checks and budgets are part of this statement. -/
theorem compiled_patterns (p : Bytes.Program) (splits : List Split) (bytes : List UInt8)
    (built : assemble p splits = .ok bytes) :
    Implements p splits bytes := by
  obtain ⟨v, layout, body, hv, hl, hb, decisions⟩ := assemble_outcome p splits bytes built
  obtain ⟨w, hw, _, fields, _⟩ := assemble_valid p splits bytes built
  rw [hv, Option.some.injEq] at hw
  subst w
  exact ⟨v, layout, body, hv, hl, hb, by rw [fields, recognize_eq]; intro; rfl, decisions⟩

/-- A successful named compilation with patterns preserves the checked
entry's bindings. The remaining decision uses the existing byte lowering.
This statement assumes the frontend assigned the intended types. -/
theorem compile_named (source : String) (entry : Surface.Checked) (bytes : List UInt8)
    (named : Parser.isNamed source = true) (checked : Surface.checkNamed source = .ok entry)
    (hosts : entry.contracts.isEmpty = false) (patterns : entry.patterns.isEmpty = false)
    (ok : compileProgram source = .ok bytes) :
    Implements (Bytes.lower entry) entry.patterns bytes := by
  apply compiled_patterns
  by_cases size : source.utf8ByteSize > 65536
  · simp [compileProgram, size, Bind.bind, Except.bind] at ok
  simpa [compileProgram, size, named, checked, hosts, patterns, Bind.bind, Except.bind] using ok

/-- In core syntax the parsed splits have explicit scopes and types.
The same preservation statement holds after those checks succeed. -/
theorem compile_core (source : String) (contracts : List (UInt8 × Bytes.Contract))
    (e : Surface.Plan) (splits : List Split) (bytes : List UInt8)
    (core : Parser.isNamed source = false)
    (parsed : Parser.parseProgram source = .ok (contracts, e, splits))
    (patterns : splits.isEmpty = false) (ok : compileProgram source = .ok bytes) :
    Implements (Bytes.lowerCore contracts e) splits bytes := by
  apply compiled_patterns
  by_cases size : source.utf8ByteSize > 65536
  · simp [compileProgram, size, Bind.bind, Except.bind] at ok
  simpa [compileProgram, size, core, parsed, patterns, Bind.bind, Except.bind] using ok

end Shikaku.Pattern
