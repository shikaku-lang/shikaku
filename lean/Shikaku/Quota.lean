import Shikaku.Preparation

/-!
# Does a request fit the remaining quota?

In [quota.shk](../../examples/quota.shk), 90 bytes used plus 10 requested
fits a 100-byte limit. With one more byte it does not. The comparison
must also reject `MAX + 1 <= MAX` without storing the sum in a word.

Prove the window expansion for arbitrary word slots. Then compare
both encodings with the same specification for this particular
entry layout. [Check.lean](../Check.lean) tests the source text separately.
-/

set_option autoImplicit false

namespace Shikaku.Quota

/-- The specification is addition in `Nat`, even when a machine sum
would need 65 bits. If used exceeds limit, even a zero request fails.
Otherwise the limit lies in the window exactly when the sum is too big. -/
theorem fits_iff (used request limit : Nat) :
    (decide (used ≤ limit) && !validAt used request limit) = true ↔
      used + request ≤ limit := by
  -- Expand the half-open window. From left to right, the first test
  -- rules out a limit before the start, leaving only the upper end.
  -- Conversely, a fitting sum bounds used and excludes the window.
  have window := validAt_iff used request limit
  cases h : validAt used request limit <;> simp [h] at window ⊢ <;> omega

/-- The bounded calculation needs only a comparison and a guarded
subtraction. Convert each operand separately before adding in the spec. -/
theorem fits64_iff (used request limit : UInt64) :
    (decide (used ≤ limit) && !validAt64 used request limit) = true ↔
      used.toNat + request.toNat ≤ limit.toNat := by
  -- Unsigned order agrees with natural order. The grant proof supplies
  -- the same agreement for the window, including when used > limit.
  rw [validAt64_eq, ← fits_iff, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le]

/-- Equality of Booleans makes the rewrite usable under negation, in an
alternative, or in a match arm. The slots need not be distinct. -/
theorem lower_eq (f : Facts) (a b c : UInt8) :
    (Expr.sumLe a b c).eval f = decide (f.words a + f.words b ≤ f.words c) := by
  -- The core gives the window by its endpoints. Replace it with the
  -- equivalent age test to apply the arithmetic identity above.
  have window : decide (f.words a ≤ f.words c ∧ f.words c < f.words a + f.words b) =
      validAt (f.words a) (f.words b) (f.words c) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, validAt_iff]
  change (decide (f.words a ≤ f.words c) &&
    !decide (f.words a ≤ f.words c ∧ f.words c < f.words a + f.words b)) = _
  rw [window, Bool.eq_iff_iff, fits_iff, decide_eq_true_eq]

/-- The window expansion checks the lower bound and excludes the
half-open window. Pin its bytes independently of the compiler. -/
def windowProgram : List UInt8 :=
  [0x53, 0x48, 0x4b, 1, 2, 0, 2, 2, 11, 0,
   2, 0, 2, 1, 2, 2, 12, 0, 5, 0, 6, 0]

/-- The [v0.2 vector](../../docs/ARITHMETIC.md#check-the-cost) reads used,
request, and limit in that order. Selector 2 means inclusive comparison. -/
def program : List UInt8 :=
  [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 2, 2, 13, 2]

theorem assembled :
    assemble (.sumCmp .le (.word 0) (.word 1) (.word 2)) = some program := by rfl

/-- The instruction compares natural numbers. An over-limit sum yields
`some false` even when the sum does not fit a machine word. -/
theorem decision (f : Facts) :
    execute f program 4 = some (decide (f.words 0 + f.words 1 ≤ f.words 2)) := by
  rw [bytecode_correct f _ _ _ assembled (by decide)]
  rfl

/-- The window expansion and the sum instruction give the same decision
at their respective budgets. The execution costs differ. -/
theorem window_eq_sum (f : Facts) :
    execute f windowProgram 9 = execute f program 4 := by
  have expanded : assemble (.sumLe 0 1 2) = some windowProgram := by rfl
  rw [bytecode_correct f _ _ _ expanded (by decide), lower_eq, decision]

/-- Three machine words suffice, including any pair whose mathematical
sum is too large to store. No padding or other tables are needed. -/
theorem finite_decision (used request limit : UInt64) :
    executeFinite { words := [used, request, limit] } program 4 =
      some (decide (used.toNat + request.toNat ≤ limit.toNat)) := by
  -- Decode the literal and discharge the three length checks on this
  -- layout. The total model now reads exactly the three supplied words.
  let f : FiniteFacts := { words := [used, request, limit] }
  have enough : f.covers (requiredInputs (compile (.sumCmp .le (.word 0) (.word 1) (.word 2)))) = true := by rfl
  rw [executeFinite_eq f program 4 (compile (.sumCmp .le (.word 0) (.word 1) (.word 2))) rfl, ite_eq_left enough, decision]
  rfl

end Shikaku.Quota
