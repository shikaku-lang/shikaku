import Shikaku.Preparation

/-!
# Can we recover the grant bytecode from its specification?

At tick 39 a grant starting at 10 with lifetime 30 must pass. At 40 it
must fail. What if we supply the facts and the desired answers and leave
the entire scalar instruction list unknown?

The [SAT experiment](SymbolicGrant.lean) asks a solver to pick the
instruction bytes. Here we ask what an arbitrary program would have
to do to explain the same observations. With a four-instruction budget
the possibilities narrow to a family small enough to enumerate using
the ordinary [interpreter](Shikaku/Compiler.lean). Unification then
fills the program holes independently of the SAT solver.

The input slots, budget, and probes are ours. We import neither the grant
nor the quota program. The last section crosses the [wire boundary](Shikaku/Wire.lean)
so we can compare actual bytes with the compiler in CI.
-/

set_option autoImplicit false

namespace Synthesis
open Shikaku

abbrev Spec := Facts → Bool

/-- Read the claim tick, lifetime in ticks, and current tick from slots
0, 1, and 2. Addition is mathematical even when the end needs 65 bits. -/
def grant (f : Facts) : Bool :=
  decide (f.words 0 ≤ f.words 2 ∧ f.words 2 < f.words 0 + f.words 1)

/-- Use the same slots for bytes used, bytes requested, and a byte limit.
Changing the specification should change what we synthesize. -/
def quota (f : Facts) : Bool :=
  decide (f.words 0 + f.words 1 ≤ f.words 2)

/-- Hold every other input fixed. A change in an unused slot could
otherwise explain a change in the answer. -/
def sample (x y z : Nat) : Facts :=
  { representatives with words := fun i =>
      if i = 0 then x else if i = 1 then y else if i = 2 then z else 0 }

-- At the base point the grant passes and the quota fails. Vary each
-- word separately by one so that both answers flip on every row.
def base := sample 10 30 39
def left := sample 9 30 39
def middle := sample 10 29 39
def right := sample 10 30 40

def probes := [base, left, middle, right]

-- At tick 10 the lower bound distinguishes the start from the lifetime.
-- At limit 41 the sum fits with room to spare, ruling out equality.
def tests := probes ++ [sample 10 30 10, sample 10 30 41]

/-- The unknown p may use any scalar opcode and any literal. A failed
run or an extra stack entry cannot explain even a negative example. -/
def Matches (spec : Spec) (p : List Op) : Prop :=
  p.length ≤ 4 ∧ ∀ f ∈ tests, run f p [] = some [.flag (spec f)]

/-- The pruning argument below applies only when each of the three
single-word changes reverses the decision. Check this for each spec. -/
abbrev changes (spec : Spec) : Prop :=
  spec base ≠ spec left ∧ spec base ≠ spec middle ∧ spec base ≠ spec right

/-! ## From arbitrary bytecode to 24 possibilities -/

/-- Start two runs on the same stack. If only word i can differ, opposite
answers force a load of i somewhere before the last instruction. This
holds even when earlier operations left values on the stack. -/
private theorem needs {spec : Spec} (x y : Facts) (flip : spec x ≠ spec y)
    (i : UInt8) (diff : ∀ j, j ≠ i → x.words j = y.words j)
    (fl : x.flags = y.flags) (ids : x.ids = y.ids) (ops : List Op) (s : Stack)
    (a : run x ops s = some [.flag (spec x)]) (b : run y ops s = some [.flag (spec y)]) :
    Op.word i ∈ ops.dropLast := by
  induction ops generalizing s with
  | nil =>
    simp [run] at a b
    grind
  | cons op ops ih =>
    -- A load at the head suffices unless it ends the program. In that
    -- case it would leave a word on top instead of the required flag.
    by_cases used : op = .word i
    · subst op
      cases ops with
      | nil => simp [run, step] at a
      | cons => simp

    -- Every other instruction sees the same operands and relevant
    -- facts. Failure contradicts success. On success the suffix starts
    -- from a common stack, precisely the induction hypothesis.
    have same : step x op s = step y op s := by
      unfold step
      split <;> first | rfl | rw [fl] | rw [ids] | simp_all
    simp only [run, same] at a b
    cases h : step y op s <;> simp [h] at a b
    have m := ih _ a b
    cases ops <;> simp_all

/-- Every order remains possible until we consult the decisions. -/
private def arrangements (x y z : Op) : List (List Op) :=
  [[x, y, z], [x, z, y], [y, x, z], [y, z, x], [z, x, y], [z, y, x]]

/-- Three distinct loads in at most three positions fill every position.
The length bound also excludes unrelated loads and arbitrary literals. -/
private theorem perms (xs : List Op) (h : xs.length ≤ 3)
    (h0 : Op.word 0 ∈ xs) (h1 : Op.word 1 ∈ xs) (h2 : Op.word 2 ∈ xs) :
    xs ∈ arrangements (.word 0) (.word 1) (.word 2) := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ =>
    simp [arrangements] at * <;> grind

/-- The scalar instructions that consume three words and leave a flag. -/
private def endings : List Op := [.sumCmp .eq, .sumCmp .lt, .sumCmp .le, .within]

/-- Check the list of endings against every constructor of Op. A future
instruction capable of finishing the job would require revisiting it. -/
private theorem lastOp (x : Facts) (b : Bool) (ys : List Op) (op : Op)
    (a : run x (ys ++ [op]) [] = some [.flag b])
    (h : ys ∈ arrangements (.word 0) (.word 1) (.word 2)) : op ∈ endings := by
  -- Even with arbitrary indices, inspect the stack after those three
  -- loads. A binary comparison would leave a word below its result.
  have all (i j k : UInt8) (hr : run x [.word i, .word j, .word k, op] [] = some [.flag b]) :
      op ∈ endings := by
    cases op <;> try cases hr
    case within => simp [endings]
    case sumCmp cmp => cases cmp <;> simp [endings]

  -- Apply the same stack argument in each possible load order.
  simp [arrangements] at h
  rcases h with h | h | h | h | h | h <;> subst ys <;> apply all _ _ _ a

/-- Six load orders times four endings. The next proof is why we are
allowed to search this particular family. -/
def candidates : List (List Op) :=
  (arrangements (.word 0) (.word 1) (.word 2)).flatMap fun xs =>
    endings.map (fun op => xs ++ [op])

/-- Begin with a symbolic list p. Each of the first four observations
constrains the same list. Together they rule out every shorter program
and every other shape within budget. -/
theorem restrict {spec : Spec} {p : List Op}
    (flip : changes spec) (ok : Matches spec p) : p ∈ candidates := by
  obtain ⟨len, passes⟩ := ok
  obtain ⟨x, y, z⟩ := flip

  -- A single changed slot accounts for each difference from the base.
  have atBase := passes base (by simp [tests, probes])
  have r0 := needs base left x 0 (by intro j hj; simp [base, left, sample, hj])
    rfl rfl p [] atBase (passes _ (by simp [tests, probes]))
  have r1 := needs base middle y 1 (by intro j hj; simp [base, middle, sample, hj])
    rfl rfl p [] atBase (passes _ (by simp [tests, probes]))
  have r2 := needs base right z 2 (by intro j hj; simp [base, right, sample, hj])
    rfl rfl p [] atBase (passes _ (by simp [tests, probes]))

  -- Reserve the last instruction for producing the final flag. The
  -- three forced loads occupy the entire remaining budget.
  have ne : p ≠ [] := by
    intro h
    simp [h] at r0
  have loads := perms p.dropLast (by simp; omega) r0 r1 r2
  have whole := List.dropLast_concat_getLast ne
  have last := lastOp base (spec base) _ (p.getLast ne) (by rw [whole]; exact atBase) loads
  exact List.mem_flatMap.mpr ⟨_, loads, List.mem_map.mpr ⟨_, last, whole⟩⟩

/-! ## Let the existing interpreter fill the holes -/

/-- Check the exact final stack using the same run as ordinary execution. -/
private def passes (spec : Spec) (p : List Op) (f : Facts) : Bool :=
  match run f p [] with
  | some [.flag b] => b == spec f
  | _ => false

/-- A finite search in the reduced family. Anyone using it with a new
specification must justify the restriction and check the survivors. -/
def solve (spec : Spec) (fs : List Facts) : List (List Op) :=
  candidates.filter fun p => fs.all (passes spec p)

/-- Every match survives the filter. This direction is what lets us
rule out alternatives without trusting the search for completeness. -/
private theorem keep {spec : Spec} {p : List Op}
    (flip : changes spec) (ok : Matches spec p) : p ∈ solve spec tests := by
  refine List.mem_filter.mpr ⟨restrict flip ok, List.all_eq_true.mpr ?_⟩
  intro f hf
  simp [passes, ok.2 f hf]

-- Four observations suffice for pruning, yet they still leave
-- ambiguity. See what the two extra boundary cases buy us below.
#guard candidates.length == 24
#guard (solve grant probes).length == 2
#guard (solve quota probes).length == 4

/-- Ask for the entire surviving list to be a singleton. To check rfl,
Lean reduces the search and infers the missing instructions. A second
survivor would make this definition fail to elaborate. -/
def inferGrant : {p : List Op // solve grant tests = [p]} := ⟨_, rfl⟩

/-- The same query has two answers for quota. Infer both independently. -/
def inferQuota : {ps : List Op × List Op // solve quota tests = [ps.1, ps.2]} :=
  ⟨(_, _), rfl⟩

/-- Replay the inferred instructions on arbitrary facts. The interval
theorem connects the VM's age test to the specification's upper bound. -/
theorem grant_run (f : Facts) :
    run f inferGrant.val [] = some [.flag (grant f)] := by
  simp [inferGrant, run, step]
  unfold grant
  rw [Bool.eq_iff_iff, validAt_iff, decide_eq_true_eq]

/-- Any four-instruction match must be the inferred program. In the
other direction, the all-input proof implies every observation. -/
theorem grant_iff (p : List Op) :
    Matches grant p ↔ p = inferGrant.val := by
  constructor
  · intro h
    have compatible := keep (by decide) h
    rw [inferGrant.property] at compatible
    exact List.mem_singleton.mp compatible
  · rintro rfl
    exact ⟨by decide, fun f _ => grant_run f⟩

/-- One result uses the given order. The other adds the same two
quantities in reverse, so commutativity closes the second proof. -/
theorem quota_runs (f : Facts) :
    run f inferQuota.val.1 [] = some [.flag (quota f)] ∧
    run f inferQuota.val.2 [] = some [.flag (quota f)] := by
  exact ⟨rfl, by simp [inferQuota, run, step, quota, SumCmp.test, Nat.add_comm]⟩

/-- Both programs work, but their encodings differ. -/
theorem distinct : serialize inferQuota.val.1 ≠ serialize inferQuota.val.2 := by decide

/-- These two programs account for every match within the same budget. -/
theorem quota_iff (p : List Op) :
    Matches quota p ↔ p = inferQuota.val.1 ∨ p = inferQuota.val.2 := by
  constructor
  · intro h
    have compatible := keep (by decide) h
    rw [inferQuota.property] at compatible
    simpa using compatible
  · rintro (rfl | rfl)
    · exact ⟨by decide, fun f _ => (quota_runs f).1⟩
    · exact ⟨by decide, fun f _ => (quota_runs f).2⟩

/-! ## Are these the only bytes that work? -/

/-- Use the ordinary serializer after synthesis. -/
def program := serialize inferGrant.val

/-- On total facts the only remaining runtime condition is the budget.
Decoding cancels serialization, leaving the previously proved run. -/
theorem replay (f : Facts) (budget : Nat) :
    execute f program budget = if 4 ≤ budget then some (grant f) else none := by
  have ok := grant_run f
  have good : fits inferGrant.val = true := by decide
  have len : inferGrant.val.length = 4 := rfl
  by_cases h : 4 ≤ budget <;> simp [program, execute, roundtrip, good, len, ok, h, guard]

/-- Invert a successful wire execution. After decoding and admission,
the only way to return a Boolean is to have exactly that flag left. -/
private theorem runs {bytes : List UInt8} {budget : Nat} {p : List Op}
    (ok : ∀ f ∈ tests, execute f bytes budget = some (grant f))
    (d : deserialize bytes = some p) (f : Facts) (hf : f ∈ tests) :
    run f p [] = some [.flag (grant f)] := by
  have success := ok f hf
  simp [execute, d, guard] at success
  split at success
  · cases hr : run f p [] <;> simp [hr] at success <;> grind
  · simp [failure] at success

/-- Even a program that only agrees on the six observations needs at
least four instructions. The header takes four bytes and each instruction
takes at least two, so the file must occupy at least 4 + 2 x 4 bytes. -/
theorem minimum (bytes : List UInt8) (budget : Nat)
    (ok : ∀ f ∈ tests, execute f bytes budget = some (grant f)) :
    4 ≤ instructionCount bytes ∧ 12 ≤ bytes.length := by
  cases d : deserialize bytes with
  | none => simpa [execute, d] using ok base (by simp [tests, probes])
  | some p =>
    -- Longer programs already meet the bound. Any shorter one would
    -- match the probes and hence equal the four-instruction result.
    have bound : 4 ≤ p.length := by
      by_cases small : p.length ≤ 4
      · have proof : Matches grant p := ⟨small, runs ok d⟩
        rw [(grant_iff p).mp proof]
        exact Nat.le_refl 4
      · omega

    -- Wide literals can only increase the space required.
    have bytesBound := (decoded_size _ _ d).1
    exact ⟨by simpa [instructionCount, d] using bound, by omega⟩

/-- Success with budget four supplies the length bound for grant_iff. -/
private theorem exact_ops (bytes : List UInt8)
    (ok : ∀ f ∈ tests, execute f bytes 4 = some (grant f)) :
    deserialize bytes = some inferGrant.val := by
  cases d : deserialize bytes with
  | none => simpa [execute, d] using ok base (by simp [tests, probes])
  | some p =>
    suffices Matches grant p by rw [(grant_iff p).mp this]
    have h := (validation_iff base bytes 4).mp (by rw [ok _ (by simp [tests, probes])]; rfl)
    exact ⟨by simpa [instructionCount, d] using h.2, runs ok d⟩

/-- Every successfully decoded short instruction re-encodes exactly.
For the short literal, its operand fits in a byte by construction. -/
private theorem short_inverse (opcode arg : UInt8) (op : Op) (ok : Op.decode opcode arg = some op) :
    op.encode = [opcode, arg] := by
  unfold Op.decode at ok
  split at ok <;> cases ok <;> try rfl
  simp [Op.encode]
  exact arg.toNat_lt

/-- Isolate the encoding of a nonliteral instruction. Wide immediates
can only decode as literals, so a successful head must be short. -/
private theorem short_head (bytes : List UInt8) (op : Op) (rest : List Op)
    (ok : decodeBody bytes = some (op :: rest)) (notLit : ∀ n, op ≠ .lit n) :
    ∃ tail, bytes = op.encode ++ tail ∧ decodeBody tail = some rest := by
  match bytes with
  | [] | [_] => simp [decodeBody] at ok
  | a :: b :: bs =>
    unfold decodeBody at ok
    split at ok
    · -- A wide immediate is either malformed or the excluded literal.
      split at ok
      · dsimp only at ok
        split at ok
        · simp at ok
          grind
        · contradiction
      · contradiction
    · -- Invert the first two bytes, leaving the rest for the next step.
      cases h : Op.decode a b <;> simp [h] at ok
      obtain ⟨e, rfl⟩ := ok
      exact ⟨bs, by rw [short_inverse _ _ _ h]; rfl, e⟩

/-- With budget four, the six observations uniquely determine even the
wire bytes. Conversely, replay on all facts includes these six cases. -/
theorem unique (bytes : List UInt8) :
    (∀ f ∈ tests, execute f bytes 4 = some (grant f)) ↔ bytes = program := by
  constructor
  · intro h
    -- Recover the decoded list first. The decoder then forces the
    -- header and one canonical byte pair per recovered instruction.
    have ok := exact_ops bytes h
    unfold deserialize at ok
    split at ok
    · simp only [inferGrant, List.cons_append, List.nil_append] at ok
      obtain ⟨_, rfl, h0⟩ := short_head _ _ _ ok (by simp)
      obtain ⟨_, rfl, h1⟩ := short_head _ _ _ h0 (by simp)
      obtain ⟨_, rfl, h2⟩ := short_head _ _ _ h1 (by simp)
      obtain ⟨tail, rfl, ht⟩ := short_head _ _ _ h2 (by simp)

      -- The remainder decoded to zero instructions. The upper bound
      -- on its encoded size leaves room only for the four-byte header.
      have size := (decoded_size (0x53 :: 0x48 :: 0x4b :: 1 :: tail) [] ht).2
      have nil : tail = [] := by simpa using size
      subst tail
      rfl
    · contradiction
  · rintro rfl f _
    exact replay f 4

/-- A host with finite tables must supply the three words and pay for
four instructions. Missing inputs and insufficient budget yield none,
including on requests whose decision would have been false. -/
theorem finite (f : FiniteFacts) (budget : Nat) :
    executeFinite f program budget =
      if 3 ≤ f.words.length ∧ 4 ≤ budget then some (grant f.total) else none := by
  -- Separate table coverage from execution, then compute exactly
  -- which lengths the synthesized loads require.
  rw [executeFinite_eq f program budget inferGrant.val (roundtrip _), replay]
  have shape : requiredInputs inferGrant.val = { words := 3 } := rfl
  by_cases h : 3 ≤ f.words.length <;> simp [shape, FiniteFacts.covers, h]

-- A malformed stack, a short table, and a short budget all prevent a
-- decision. At full budget the end of the interval is an ordinary denial.
#guard !validate (serialize [.not])
#guard validate program
#guard executeFinite { words := [10, 30] } program 4 == none
#guard executeFinite { words := [10, 30, 40] } program 3 == none
#guard executeFinite { words := [10, 30, 40] } program 4 == some false

end Synthesis
