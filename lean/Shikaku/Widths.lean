import Shikaku.Preparation
import Shikaku.Surface.Selector

/-!
# Which host words represent a Shikaku integer?

In [RFC 0001](../../rfcs/0001-unsigned-integers.md), the first counter
in the quota has four bits. The host supplies an entire word at slot
zero. The value 15 fits. A word containing 16 must deny, even when a
caller negates the only use of the counter. Masking off the high bits
would turn 16 into zero.

The frontend resolves the concrete widths before it calls `protect`.
We prove the effect of those guards for any supplied layout, independent
of how they were discovered. This does not verify parsing or inference.
-/

set_option autoImplicit false

namespace Shikaku.Widths

/-- A width in bits bounds a natural value, not intermediate arithmetic.
Project the operands to naturals before adding: two four-bit counters
may sum to 30. Addition in `Fin 16` would instead give 14. -/
abbrev Unsigned (width : Nat) := Fin (2 ^ width)

/-- The caller has already checked the width (1 through 64). Compute
the inclusive maximum in Nat before converting it to a machine word.
In particular, the exclusive bound 2^64 itself need not fit. -/
def guard (index : UInt8) (width : Nat) : Expr .flag :=
  .le (.word index) (.lit (2 ^ width - 1 : Nat).toUInt64)

/-- Apply each check to the accumulated decision, never to an operand
of a user-written negation. Evaluating that decision first leaves only
one live Boolean below the next comparison. -/
def protect (checks : List (UInt8 × Nat)) (body : Expr .flag) : Expr .flag :=
  checks.foldl (fun acc slot => .and acc (guard slot.1 slot.2)) body

/-- On a supported width, the comparison admits all and only the
natural values represented by that many bits. -/
theorem guard_iff (index : UInt8) (width : Nat) (f : Facts) (bounded : width ≤ 64) :
    (guard index width).eval f = true ↔ f.words index < 2 ^ width := by
  -- The natural maximum is strictly below 2^64, so the literal
  -- conversion cannot wrap. Positivity makes subtraction by one exact.
  have limit : 2 ^ width ≤ (2 : Nat) ^ 64 := Nat.pow_le_pow_right (by decide) bounded
  have last : 2 ^ width - 1 < (2 : Nat) ^ 64 := by omega
  simp [guard, Expr.eval, Nat.toUInt64, Nat.mod_eq_of_lt last]
  exact Nat.le_sub_one_iff_lt (Nat.two_pow_pos width)

/-- A successful check gives a unique bounded value with the original
word. Conversely, the existence of such a value suffices for success. -/
theorem guard_value (index : UInt8) (width : Nat) (f : Facts) (bounded : width ≤ 64) :
    (guard index width).eval f = true ↔
      ∃ x : Unsigned width, x.val = f.words index ∧
        ∀ y : Unsigned width, y.val = f.words index → y = x := by
  -- Store the comparison as the bound proof in Fin. Proofs do not
  -- affect equality, so any second value with the same word agrees.
  rw [guard_iff _ _ _ bounded]
  constructor
  · intro fits
    exact ⟨⟨_, fits⟩, rfl, fun _ same => Fin.ext same⟩
  rintro ⟨x, same, _⟩
  exact same ▸ x.isLt

/-- A grant implies that every supplied slot fits and the body grants.
If those two conditions hold, the extra comparisons preserve the grant. -/
theorem protect_iff (checks : List (UInt8 × Nat)) (body : Expr .flag) (f : Facts)
    (bounded : ∀ slot ∈ checks, slot.2 ≤ 64) :
    (protect checks body).eval f = true ↔
      body.eval f = true ∧ ∀ slot ∈ checks, f.words slot.1 < 2 ^ slot.2 := by
  -- After the first comparison the accumulator includes its answer.
  -- The induction hypothesis therefore applies to any accumulator.
  induction checks generalizing body with
  | nil => simp [protect]
  | cons slot tail ih =>
    change (protect tail (.and body (guard slot.1 slot.2))).eval f = true ↔ _
    simp only [List.forall_mem_cons] at bounded
    simp [ih _ bounded.2, Expr.eval, guard_iff _ _ f bounded.1, and_assoc]

/-! ## Cost of the guard suffix -/

/-- Emission adds a fixed prefix of instructions to any continuation.
Subtrees are emitted into a suffix that includes their parent's opcode,
so the induction hypothesis must allow arbitrary suffixes. -/
private theorem emit_tail {t : Ty} (e : Expr t) (k : List Op) :
    emit e k = emit e [] ++ k := by
  -- Rather than rewrite a standalone `emit e []` into itself, split off
  -- the final suffix from an arbitrary concatenation, then use [].
  suffices ∀ l : List Op, emit e (l ++ k) = emit e l ++ k from this []
  intro l
  -- Expose one layer of the builder. Each child preserves the suffix,
  -- and prepending the parent's opcode preserves it once more.
  unfold emit
  induction e generalizing l <;> unfold ScalarWitness.build <;> grind

/-- Unfold just the two nodes added by the guard and the two leaves.
Keep the body opaque so the same suffix works for every policy. -/
private theorem compile_guard (body : Expr .flag) (i : UInt8) (w : Nat) :
    compile (.and body (guard i w)) =
      emit body [.word i, .lit (2 ^ w - 1 : Nat).toUInt64, .le, .and] := rfl

/-- The accumulated Boolean is already live. Each new comparison
loads the slot, pushes the maximum, compares, and conjoins. A wide
literal still costs one instruction regardless of encoded size. -/
theorem protect_length (checks : List (UInt8 × Nat)) (body : Expr .flag) :
    (compile (protect checks body)).length = (compile body).length + 4 * checks.length := by
  -- The suffix costs four instructions per remaining slot for any
  -- accumulator. Expose the first four instructions after its code.
  induction checks generalizing body with
  | nil => simp [protect]
  | cons slot tail ih =>
    change (compile (protect tail (.and body (guard slot.1 slot.2)))).length = _
    rw [ih]
    rw [compile_guard, compile]
    rw [emit_tail body]
    simp
    omega

/-- Hide a standalone check from recursive rewrites of `emit`. -/
private def standalone {t : Ty} (e : Expr t) (n : Nat) : Bool :=
  fitsStack (emit e []) n

/-- The stack check for a tree followed by `k` splits at the one
new live value left for `k`. This concerns the validator itself,
without assuming any facts or interpreting the program. -/
private theorem emit_stack {t : Ty} (e : Expr t) (k : List Op) (n : Nat) :
    fitsStack (emit e k) n = (standalone e n && fitsStack k (n + 1)) := by
  -- For a binary node, the right subtree starts one value higher.
  -- The final operation consumes both values and pushes one result.
  -- Ternary operations likewise start their last subtree two higher.
  unfold emit
  induction e generalizing k n <;> unfold standalone emit <;>
    unfold ScalarWitness.build <;> simp [*, fitsStack, Bool.and_assoc]

/-- For any starting depth `n`, the checked policy fits exactly when
its body fits and either there are no checks or three more values fit.
Thus the peak above `n` for a nonempty suffix is max(body peak, 3). -/
theorem protect_stack (checks : List (UInt8 × Nat)) (body : Expr .flag) (n : Nat) :
    fitsStack (compile (protect checks body)) n =
      (fitsStack (compile body) n && (checks.isEmpty || decide (n + 3 ≤ 32))) := by
  -- One guard takes the depth from n+1 through n+2, n+3, n+2, and
  -- back to n+1. Every subsequent guard starts at the same depth.
  induction checks generalizing body with
  | nil => simp [protect]
  | cons slot tail ih =>
    change fitsStack (compile (protect tail (.and body (guard slot.1 slot.2)))) n = _
    rw [ih]
    rw [compile_guard, compile]
    rw [emit_stack body, Bool.eq_iff_iff]
    simp [standalone, fitsStack]
    -- The constraint n+3 <= 32 implies both smaller bounds and
    -- discharges the peak requirement for any nonempty tail.
    grind

/-! ## Erasing widths

The frontend's core expression already records which instructions
consume words. Interpret that same tree with finite values at each
word leaf, before erasing any bounds. There is no need for another
syntax or for width metadata in a deployed program. -/

/-- All checked words have the values required by their declarations.
The static input layout supplies at most one width per word slot. -/
def InRange (checks : List (UInt8 × Nat)) (f : Facts) : Prop :=
  ∀ slot ∈ checks, f.words slot.1 < 2 ^ slot.2

/-- Unlisted slots (including word selectors) remain machine words. -/
def widthAt (index : UInt8) : List (UInt8 × Nat) → Nat
  | [] => 64
  | (i, n) :: rest => if i = index then n else widthAt index rest

/-- A successful check permits reading the original word as a finite
integer, without reducing it modulo the declared range. Unlisted words
fit by construction of the host table. -/
private theorem read_fits (checks : List (UInt8 × Nat)) (f : FiniteFacts)
    (ok : InRange checks f.total) (index : UInt8) :
    f.total.words index < 2 ^ widthAt index checks := by
  induction checks with
  | nil => exact UInt64.toNat_lt_size (f.words[index.toNat]?.getD 0)
  | cons slot tail ih =>
    -- The first matching slot gives the necessary inequality. Skipping
    -- any other slot preserves the checks for every remaining word.
    rcases slot with ⟨i, n⟩
    by_cases h : i = index
    · subst i
      simpa [widthAt] using ok (index, n) (by simp)
    simp [widthAt, h]
    exact ih (fun s mem => ok s (List.mem_cons_of_mem _ mem))

/-- Word leaves carry their individual bit widths. Only the projection
to Nat enters a comparison, so two different widths can share a rule. -/
abbrev Bounded : Ty → Type
  | .word => (n : Nat) × Unsigned n
  | .flag => Bool
  | .ident => Identifier

/-- Evaluate the typed tree over bounded inputs. A literal has already
passed contextual checking; storing it as a machine word retains the
same number. As in the core, this is a total model. The execution
theorem below requires every loaded slot to be present. -/
def source (checks : List (UInt8 × Nat)) (f : FiniteFacts) (ok : InRange checks f.total) :
    {t : Ty} → Expr t → Bounded t
  | _, .word i => ⟨widthAt i checks, ⟨f.total.words i, read_fits checks f ok i⟩⟩
  | _, .lit n => ⟨64, ⟨n.toNat, n.toNat_lt_size⟩⟩
  | _, .bool b => b
  | _, .flag i => f.total.flags i
  | _, .ident i => f.total.ids i

  -- Only word operands change representation. A Boolean result can
  -- feed any enclosing connective, including negation.
  | _, .not a => !(source checks f ok a)
  | _, .and a b => source checks f ok a && source checks f ok b
  | _, .or a b => source checks f ok a || source checks f ok b
  | _, .eqId a b => decide (source checks f ok a = source checks f ok b)

  -- The field widths may differ. Compare their mathematical values,
  -- not the pairs of widths and values.
  | _, .eqWord a b => decide ((source checks f ok a).2.val = (source checks f ok b).2.val)
  | _, .lt a b => decide ((source checks f ok a).2.val < (source checks f ok b).2.val)
  | _, .le a b => decide ((source checks f ok a).2.val ≤ (source checks f ok b).2.val)
  | _, .bits op a b => op.test (source checks f ok a).2.val (source checks f ok b).2.val

  -- Project before adding. Neither a window endpoint nor a sum needs
  -- to fit back into the field from which its first operand came.
  | _, .within a b c =>
    let start := (source checks f ok a).2.val
    let now := (source checks f ok c).2.val
    decide (start ≤ now ∧ now < start + (source checks f ok b).2.val)
  | _, .sumCmp op a b c =>
    op.test (source checks f ok a).2.val (source checks f ok b).2.val (source checks f ok c).2.val

/-- Discard only the evidence of the word's width. -/
def erase : (t : Ty) → Bounded t → t.Val
  | .word, x => x.2.val
  | .flag, b => b
  | .ident, i => i

/-- Erasing an in-range value preserves the answer for every core
operation, also when a caller embeds the operation in a larger tree. -/
theorem erase_correct (checks : List (UInt8 × Nat)) (f : FiniteFacts)
    (ok : InRange checks f.total) {t : Ty} (e : Expr t) :
    erase t (source checks f ok e) = e.eval f.total := by
  -- Each leaf retains its exact value. At an internal node, rewrite
  -- the children by the induction hypotheses. All operators now act
  -- on the same natural numbers, flags, or identifiers.
  induction e <;> simp only [erase, source, Expr.eval] at * <;> simp_all

/-- Given successful assembly, a sufficient budget, and complete host
tables, execution grants exactly when the selector checks pass and the
bounded inputs exist and satisfy the original body. Invalid words deny
even when the body is negated. Missing inputs are excluded, not false. -/
theorem entry_iff (checks : List (UInt8 × Nat)) (selectors : List (Expr .flag))
    (body : Expr .flag) (f : FiniteFacts) (bytes : List UInt8) (budget : Nat)
    (bounded : ∀ slot ∈ checks, slot.2 ≤ 64)
    (built : assemble (protect checks (Surface.guardPolicy selectors body)) = some bytes)
    (enough : (compile (protect checks (Surface.guardPolicy selectors body))).length ≤ budget)
    (present : f.covers (requiredInputs
      (compile (protect checks (Surface.guardPolicy selectors body)))) = true) :
    executeFinite f bytes budget = some true ↔
      (∀ test ∈ selectors, test.eval f.total = true) ∧
        ∃ ok : InRange checks f.total, source checks f ok body = true := by
  -- Successful assembly fixes the bytes. Decode them to establish
  -- that the coverage assumption applies to the actual program.
  have decoded : deserialize bytes =
      some (compile (protect checks (Surface.guardPolicy selectors body))) := by
    simp only [assemble] at built
    split at built
    · cases built
      exact roundtrip _
    contradiction

  -- Complete tables let the finite evaluator use the total correctness
  -- theorem. Peel the width checks off the entire selector-guarded body.
  rw [executeFinite_eq _ _ _ _ decoded, ite_eq_left present,
    bytecode_correct _ _ _ _ built enough, Option.some.injEq,
    protect_iff _ _ _ bounded, Surface.guardPolicy_iff]

  -- Forward: the guards justify constructing finite values. Backward:
  -- erase those values and recover the same body on the original words.
  constructor
  · rintro ⟨⟨allows, valid⟩, ok⟩
    refine ⟨valid, ok, ?_⟩
    exact (erase_correct checks f ok body).trans allows
  rintro ⟨valid, ok, allows⟩
  exact ⟨⟨(erase_correct checks f ok body).symm.trans allows, valid⟩, ok⟩

/-! ## Quota with four-bit counters and a five-bit limit -/

/-- A fixed independent vector: the header, three loads and a sum
comparison, then each original word compared against its own maximum.
The three inclusive bounds are 2^4 - 1, 2^4 - 1, and 2^5 - 1. -/
def quotaProgram : List UInt8 :=
  [0x53, 0x48, 0x4b, 1,
   2, 0, 2, 1, 2, 2, 13, 2,
   2, 0, 4, 15, 11, 0, 6, 0,
   2, 1, 4, 15, 11, 0, 6, 0,
   2, 2, 4, 31, 11, 0, 6, 0]

/-- For any three machine words, including out-of-range counters,
the 16 instructions decide the exact quota and all three ranges. -/
theorem quota_decision (used request limit : UInt64) :
    executeFinite { words := [used, request, limit] } quotaProgram 16 =
      some (decide (used.toNat + request.toNat ≤ limit.toNat ∧
        used.toNat < 16 ∧ request.toNat < 16 ∧ limit.toNat < 32)) := by
  -- The source body compiles to four instructions; each of the
  -- three guarded slots adds four. Pin assembly and coverage before
  -- considering any actual host values.
  let f : FiniteFacts := { words := [used, request, limit] }
  let policy := protect [(0, 4), (1, 4), (2, 5)] (.sumCmp .le (.word 0) (.word 1) (.word 2))
  have built : assemble policy = some quotaProgram := by rfl
  have enough : (compile policy).length ≤ 16 := by decide +revert
  have present : f.covers (requiredInputs (compile policy)) = true := by rfl
  rw [executeFinite_eq f quotaProgram 16 (compile policy) rfl, ite_eq_left present,
    bytecode_correct _ _ _ _ built enough]

  -- The literal maxima are inclusive. Recover the exclusive source
  -- bounds without adding one to any actual host word.
  change some (((decide (used.toNat + request.toNat ≤ limit.toNat) &&
    decide (used.toNat ≤ 15)) && decide (request.toNat ≤ 15)) &&
    decide (limit.toNat ≤ 31)) = _
  rw [Option.some.injEq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

end Shikaku.Widths
