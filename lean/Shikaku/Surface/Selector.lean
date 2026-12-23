import Shikaku.Surface.Match

/-!
# From the host's selector to a single active arm

The [caveat example](../../../docs/ENUMS.md) binds `[ReadOnly, ExpiresAt]`
to one flag. True means position zero, so the first arm simply tests that
flag. With a word selector, each arm instead tests its own numeric position.

The frontend supplies the bodies in the order written in the entry binding.
Neither declaration order nor wire field numbers determine these positions.
On complete facts, we show that evaluating the eager tree gives the answer
at the selected position, assuming that position exists.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- A slot holding the position of a recognized variant. -/
inductive Selector where
  | bit (index : UInt8)
  | ordinal (index : UInt8)

/-- A flag distinguishes two cases. A word can store many more, but
each position must also fit in a single bytecode literal. -/
def Selector.capacity : Selector → Nat
  | .bit _ => 2
  | .ordinal _ => 256

/-- Interpret the selector independently of the expressions we emit. -/
def Selector.position (s : Selector) (f : Facts) : Nat :=
  match s with
  | .bit index => if f.flags index then 0 else 1
  | .ordinal index => f.words index

/-- Construct a test for one position in the entry's binding order. -/
private def testAt (s : Selector) (n : Nat) : Expr .flag :=
  match s with
  | .bit index => if n == 0 then .flag index else .not (.flag index)
  | .ordinal index => .eqWord (.word index) (.lit n.toUInt8)

/-- On representable positions, the emitted test identifies exactly
the position the host supplied. -/
private theorem testAt_iff (s : Selector) (n : Nat) (f : Facts) (fits : n < s.capacity) :
    (testAt s n).eval f = true ↔ s.position f = n := by
  cases s with
  | bit index =>
    -- A bit has no third meaning. For each legal position, substitute
    -- both possible flag values in the selector and its generated test.
    change n < 2 at fits
    have two : n = 0 ∨ n = 1 := by omega
    rcases two with rfl | rfl <;> cases h : f.flags index <;>
      simp [testAt, Selector.position, Expr.eval, h]
  | ordinal index =>
    -- Converting 256 to a byte would alias position zero. The bound
    -- makes reduction modulo 256 the identity here.
    change n < 256 at fits
    simp [testAt, Selector.position, Expr.eval, Nat.toUInt8, Nat.mod_eq_of_lt fits]

/-- Pair each body in a suffix with its test. Start at `base` so that
removing a head never renumbers the bodies that follow it. -/
private def numberArms (s : Selector) (base : Nat) : List (Expr .flag) → List Guarded
  | [] => []
  | body :: rest => (testAt s base, body) :: numberArms s (base + 1) rest

/-- Once we pass the selected position, every remaining test fails. -/
private theorem past_selected (s : Selector) (f : Facts) (base : Nat)
    (bodies : List (Expr .flag)) (past : s.position f < base)
    (fits : base + bodies.length ≤ s.capacity) :
    (numberArms s base bodies).filter (fun arm => arm.1.eval f) = [] := by
  induction bodies generalizing base with
  | nil => rfl
  | cons body rest ih =>
    -- Passing one more body increases the base by one and shortens
    -- the list by one, preserving the upper bound on positions.
    simp only [List.length_cons] at fits
    rw [numberArms, List.filter_cons, ite_eq_right]
    · exact ih (base + 1) (by omega) (by omega)
    exact fun h => (Nat.ne_of_lt past) ((testAt_iff s base f (by omega)).mp h)

/-- Given a successful lookup, filtering out inactive bodies leaves
exactly the pair at that position, even if many bodies are identical. -/
private theorem selected (s : Selector) (f : Facts) (base offset : Nat)
    (bodies : List (Expr .flag)) (chosen : Expr .flag)
    (fits : base + bodies.length ≤ s.capacity) (atPos : s.position f = base + offset)
    (found : bodies[offset]? = some chosen) :
    (numberArms s base bodies).filter (fun arm => arm.1.eval f) =
      [(testAt s (s.position f), chosen)] := by
  induction bodies generalizing base offset with
  | nil => simp at found
  | cons body rest ih =>
    simp only [List.length_cons] at fits
    have test := testAt_iff s base f (by omega)
    cases offset with
    | zero =>
      -- The head is active. Its trailing suffix starts strictly beyond
      -- that position and therefore contributes no second answer.
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      have here : s.position f = base := by omega
      rw [numberArms, List.filter_cons, ite_eq_left (test.mpr here),
        past_selected _ _ _ _ (by omega) (by omega), here, found]
    | succ offset =>
      -- Discard the inactive head. Increase the base and decrease the
      -- offset by one to preserve the absolute position of the lookup.
      rw [List.getElem?_cons_succ] at found
      rw [numberArms, List.filter_cons, ite_eq_right]
      · exact ih (base + 1) offset (by omega) (by omega) found
      exact fun h => (Nat.ne_of_gt (by omega : s.position f > base)) (test.mp h)

/-- Lower a nonempty match to the typed v0.1 core using the host's
explicit order. `first` gets position zero, so the rest start at one. -/
def select (s : Selector) (first : Expr .flag) (rest : List (Expr .flag)) : Expr .flag :=
  lowerMatch (testAt s 0, first) (numberArms s 1 rest)

/-- On a recognized input with representable arms, the eager expression
returns exactly the selected body's value. The successful lookup is
essential: an unknown wire tag cannot be treated as a Boolean decision. -/
theorem select_correct (s : Selector) (first : Expr .flag) (rest : List (Expr .flag))
    (f : Facts) (body : Expr .flag) (fits : (first :: rest).length ≤ s.capacity)
    (found : (first :: rest)[s.position f]? = some body) :
    (select s first rest).eval f = body.eval f := by
  -- The complete list starts at zero. Its unique successful test lets
  -- us apply the OR-of-ANDs theorem independently of the guard encoding.
  have active := selected s f 0 (s.position f) (first :: rest) body
    (by simpa using fits) (by simp) found
  rw [numberArms] at active
  exact lowerMatch_selected _ _ _ _ active

/-- Two runs of the emitted bytecode agree if both select the same
position and agree on that body's decision. Inactive inputs need not
agree. Both tables must be complete and the full cost must fit. -/
theorem select_padding (s : Selector) (first : Expr .flag) (rest : List (Expr .flag))
    (left right : Facts) (body : Expr .flag) (bytes : List UInt8) (budget : Nat)
    (fits : (first :: rest).length ≤ s.capacity)
    (found : (first :: rest)[s.position left]? = some body)
    (sameCase : s.position left = s.position right)
    (sameBody : body.eval left = body.eval right)
    (built : assemble (select s first rest) = some bytes)
    (enough : (compile (select s first rest)).length ≤ budget) :
    execute left bytes budget = execute right bytes budget := by
  -- The same list position identifies the same typed expression.
  -- Replace both executions with evaluations, then use the selector
  -- theorem on each side to discard all other answers.
  have other : (first :: rest)[s.position right]? = some body := sameCase ▸ found
  rw [bytecode_correct left _ _ _ built enough, bytecode_correct right _ _ _ built enough,
    select_correct _ _ _ _ _ fits found, select_correct _ _ _ _ _ fits other, sameBody]

/-- Guard a word selector at the root of the entry policy. With 256
variants, the count would wrap to zero in a byte. Compare against the
last position instead, which is at most 255 for every valid layout. -/
def ordinalGuard (index : UInt8) (count : Nat) : Expr .flag :=
  .le (.word index) (.lit (count - 1).toUInt8)

/-- The byte comparison admits precisely the positions in the entry's
nonempty selector list, including the last legal position. -/
theorem ordinalGuard_iff (index : UInt8) (count : Nat) (f : Facts)
    (positive : 0 < count) (fits : count ≤ 256) :
    (ordinalGuard index count).eval f = true ↔ f.words index < count := by
  -- The upper bound prevents wrapping. The lower bound rules out
  -- truncated subtraction, so x <= count - 1 is exactly x < count.
  have last : count - 1 < 256 := by omega
  simp [ordinalGuard, Expr.eval, Nat.toUInt8, Nat.mod_eq_of_lt last]
  exact Nat.le_sub_one_iff_lt positive

/-- Enclose the policy, including any user-written negation, in all
entry guards. Negating the match alone must never bypass these checks. -/
def guardPolicy (checks : List (Expr .flag)) (policy : Expr .flag) : Expr .flag :=
  checks.foldl (fun body valid => .and valid body) policy

/-- An entry allows exactly when the policy and every guard allow. -/
theorem guardPolicy_iff (checks : List (Expr .flag)) (policy : Expr .flag) (f : Facts) :
    (guardPolicy checks policy).eval f = true ↔
      policy.eval f = true ∧ ∀ valid ∈ checks, valid.eval f = true := by
  -- After one guard, the body for the remaining checks is the
  -- conjunction of that guard and the original body. Generalizing
  -- policy lets the induction hypothesis apply to this larger term.
  induction checks generalizing policy with
  | nil => simp [guardPolicy]
  | cons check checks ih =>
    change (guardPolicy checks (.and check policy)).eval f = true ↔ _
    simp [ih, Expr.eval, and_assoc, and_left_comm]

/-- An out-of-range ordinal forces denial even if the policy ignores
the enum or negates a helper containing the only match on it. -/
theorem guardPolicy_rejects (checks : List (Expr .flag)) (policy : Expr .flag) (f : Facts)
    (index : UInt8) (count : Nat) (positive : 0 < count) (fits : count ≤ 256)
    (required : ordinalGuard index count ∈ checks) (invalid : count ≤ f.words index) :
    (guardPolicy checks policy).eval f = false := by
  -- A grant would make this particular guard true and therefore
  -- place the ordinal strictly below the variant count.
  apply Bool.eq_false_iff.mpr
  intro grant
  have valid := ((guardPolicy_iff _ _ _).mp grant).2 _ required
  exact Nat.not_lt_of_ge invalid ((ordinalGuard_iff _ _ _ positive fits).mp valid)

end Shikaku.Surface
