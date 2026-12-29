import Shikaku.ByteWire

/-!
# When does a byte program have a decision?

[Fingerprint equality](../../examples/fingerprint.shk) takes three
instructions and two operands even when the two lengths differ. The
[wire decoder](ByteWire.lean) gives us a list of instructions. Check
their types and costs with no input bytes, then establish exactly when
a call can run. The [Rust VM](../../rust/src/bytes.rs) instead keeps
slot indices on its stack, giving us two implementations to compare.
-/

set_option autoImplicit false

namespace Shikaku.Bytes

/-- Group byte operations into leaves of the scalar calculation. Only
length and equality consume views. A scalar result above a waiting view
can never disappear, since every instruction pushes a result and no
instruction combines a scalar with a view. Thus a usable view is followed
immediately by length or by a second load and equality. -/
inductive Leaf where
  | scalar (op : Op)
  | size (i : UInt8)
  | same (i j : UInt8) (cost : UInt64)

/-- Check every load against the table, including a load below the
maximum index. A gap has no contract. Carry a charge for each occurrence
of equality, independently of whether the positions differ. -/
def group (rows : List (UInt8 × Contract)) : List Instr → Option (List Leaf)
  | [] => some []
  | .scalar op :: rest => (group rows rest).map (.scalar op :: ·)
  | .load i :: .len :: rest => do
    guard (rows.lookup i).isSome
    return .size i :: (← group rows rest)
  | .load i :: .load j :: .equal :: rest => do
    let a ← rows.lookup i
    let b ← rows.lookup j
    return .same i j (charge a b) :: (← group rows rest)
  | _ => none

/-- Logical host views in slot order. We use a total extension to
run the shape check on empty inputs. Actual calls must cover every
declared slot, even the ones that never appear in a leaf. -/
abbrev Table := List (List UInt8)

private def view (xs : Table) (i : UInt8) := xs[i.toNat]?.getD []

/-- Only admitted lengths are converted to words during execution.
Equality compares lengths first so mismatched inputs need no byte
comparisons. The other instructions run in the original scalar VM. -/
def Leaf.resolve (xs : Table) : Leaf → Op
  | .scalar op => op
  | .size i => .lit (view xs i).length.toUInt64
  | .same i j _ =>
    let x := view xs i
    let y := view xs j
    .bool (x.length == y.length && x == y)

/-- The peak of two loads and equality is one above the depth after
the equality. Length replaces its reference at that same depth. -/
def Leaf.extra : Leaf → Nat
  | .same .. => 1
  | _ => 0

/-- Return the decision and largest live depth. Count the temporary
view above an equality's result even when its actual length is zero. -/
def runLeaves (f : Facts) (xs : Table) : List Leaf → Stack → Nat → Option (Bool × Nat)
  | [], [.flag b], peak => some (b, peak)
  | [], _, _ => none
  | op :: rest, s, peak => do
    let next ← step f (op.resolve xs) s
    let high := max peak (next.length + op.extra)
    guard (high ≤ 32)
    runLeaves f xs rest next high

private theorem erased_length (s : Stack) : (erase s).length = s.length := by
  induction s with
  | nil => rfl
  | cons v s ih => cases v <;> simp [erase, ih]

/-- Changing any values preserves failure or the exact peak. For a
scalar step, the existing erasure theorem fixes the result tags. A
resolved length always pushes a word and equality always pushes a flag. -/
private theorem leaf_shape (a b : Facts) (x y : Table) (op : Leaf)
    (s t : Stack) (same : erase s = erase t) :
    (step a (op.resolve x) s).map erase = (step b (op.resolve y) t).map erase := by
  cases op with
  | scalar inst =>
    rw [Leaf.resolve, Leaf.resolve, step_erase a representatives inst s,
      step_erase b representatives inst t, same]
  | size i => simp only [Leaf.resolve, step, Option.map_some, erase, same]
  | same i j cost => simp only [Leaf.resolve, step, Option.map_some, erase, same]

/-- If the verifier produces a peak depth, every concrete run produces
a Boolean and the same peak. Conversely, no choice of values can rescue
a rejected stack shape. This assumes neither well-typed source nor a
trusted compiler. -/
theorem runLeaves_shape (a b : Facts) (x y : Table) (ops : List Leaf)
    (s t : Stack) (peak : Nat) (same : erase s = erase t) :
    (runLeaves a x ops s peak).map Prod.snd =
      (runLeaves b y ops t peak).map Prod.snd := by
  induction ops generalizing s t peak with
  | nil =>
    -- The only successful final shape is a singleton Boolean.
    have final (f : Facts) (xs : Table) (u : Stack) :
        (runLeaves f xs [] u peak).map Prod.snd =
        (runLeaves representatives [] [] (erase u) peak).map Prod.snd := by
      cases u with
      | nil => rfl
      | cons v us =>
        cases v <;> cases us <;> try rfl
        all_goals rename_i head tail; cases head <;> rfl
    rw [final a x s, final b y t, same]
  | cons op rest ih =>
    -- The next step fails in both runs or leaves equally long stacks
    -- with the same tags. The same peak check then guards both suffixes.
    have h := leaf_shape a b x y op s t same
    cases hs : step a (op.resolve x) s <;> cases ht : step b (op.resolve y) t <;>
      simp [hs, ht] at h
    · simp [runLeaves, hs, ht]
    · rename_i u v
      have lengths := congrArg List.length h
      simp only [erased_length] at lengths
      by_cases fits : max peak (v.length + op.extra) ≤ 32
      · simpa [runLeaves, hs, ht, lengths, guard, fits] using ih u v (max peak (v.length + op.extra)) h
      · simp [runLeaves, hs, ht, lengths, guard, fits]; rfl

/-- A scalar instruction stands alone. A length needs a load and an
operator, and a comparison needs two loads and an operator. -/
def Leaf.steps : Leaf → Nat
  | .scalar _ => 1
  | .size _ => 2
  | .same .. => 3

private def reservation : Leaf → Option UInt64
  | .same _ _ cost => some cost
  | _ => none

/-- Count logical pairs with the [measured scan](Bytes.lean) on the
actual views. Ignore stored costs. Missing contracts or failed length
checks leave the count undefined, never a discounted comparison. -/
def pairWork (rows : List (UInt8 × Contract)) (xs : Table) : List Leaf → Option Nat
  | [] => some 0
  | .same i j _ :: rest => do
    let a ← rows.lookup i
    let b ← rows.lookup j
    let x ← admit a (view xs i)
    let y ← admit b (view xs j)
    return (measured x y).2 + (← pairWork rows xs rest)
  | _ :: rest => pairWork rows xs rest

/-- A successful lookup names one of the rows checked at admission. -/
private theorem member {rows : List (UInt8 × Contract)} {i : UInt8} {a : Contract}
    (found : rows.lookup i = some a) : (i, a) ∈ rows := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

/-- Each grouping consumes exactly its original instructions and
reserves enough pairs for any admitted views. The suffix starts with
the same table, so its induction hypothesis needs no new assumptions. -/
private theorem group_counts (rows : List (UInt8 × Contract)) (xs : Table)
    (accepted : ∀ row ∈ rows, row.2.accepts (view xs row.1).length)
    (code : List Instr) (ops : List Leaf) (built : group rows code = some ops) :
    (ops.map Leaf.steps).sum = code.length ∧
    ∃ n, pairWork rows xs ops = some n ∧
      n ≤ ((ops.filterMap reservation).map UInt64.toNat).sum := by
  induction code using group.induct generalizing ops with
  | case1 =>
    simp [group] at built
    subst ops
    simp [pairWork]
  | case2 op rest ih =>
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp built
    obtain ⟨steps, work⟩ := ih tail ht
    simpa [Leaf.steps, List.filterMap_cons, reservation, pairWork, steps, Nat.add_comm] using work
  | case3 i rest ih =>
    simp only [group, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at built
    obtain ⟨_, _, tail, ht, rfl⟩ := built
    obtain ⟨steps, work⟩ := ih tail ht
    refine ⟨by simp [Leaf.steps, steps]; omega, ?_⟩
    simpa [List.filterMap_cons, reservation, pairWork] using work
  | case4 i j rest ih =>
    -- Recover both contracts from the validator's own lookups. The
    -- checked views carry exactly the hypotheses of measured_le.
    simp only [group, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at built
    obtain ⟨a, ha, b, hb, tail, ht, rfl⟩ := built
    obtain ⟨steps, n, work, bound⟩ := ih tail ht
    have hx : a.accepts (view xs i).length := accepted _ (member ha)
    have hy : b.accepts (view xs j).length := accepted _ (member hb)
    let x : View a := ⟨view xs i, hx⟩
    let y : View b := ⟨view xs j, hy⟩
    -- Charge the comparison once, then add the suffix in Nat.
    refine ⟨by simp [Leaf.steps, steps]; omega, (measured x y).2 + n, ?_, ?_⟩
    · simp [pairWork, ha, hb, admit, hx, hy, work, x, y]
    · simpa [List.filterMap_cons, reservation] using Nat.add_le_add (measured_le x y) bound
  | case5 t h₁ h₂ h₃ h₄ =>
    rw [group.eq_5 rows t h₁ h₂ h₃ h₄] at built
    contradiction

/-- The validator retains evidence of a complete run on representatives.
The instruction count is measured before grouping. Never discount the
extra load or the final comparison. -/
structure Validated where
  private mk ::
  contracts : List (UInt8 × Contract)
  ops : List Leaf
  steps : Nat
  pairs : UInt64
  peak : Nat
  shape : (runLeaves representatives [] ops [] 0).map Prod.snd = some peak
  private counted : ∃ code, group contracts code = some ops ∧ code.length = steps ∧
    totalCharge (ops.filterMap reservation) = some pairs

/-- Decode independently of the compiler. Charges are summed in the
checked counter proved correct by [ByteCost](ByteCost.lean). -/
def validate (bytes : List UInt8) : Option Validated := do
  let p ← decode bytes
  match h : group p.contracts p.code with
  | none => none
  | some ops =>
    match c : totalCharge (ops.filterMap reservation) with
    | none => none
    | some pairs =>
      match eq : (runLeaves representatives [] ops [] 0).map Prod.snd with
      | none => none
      | some peak => return ⟨p.contracts, ops, p.code.length, pairs, peak, eq, ⟨p.code, h, rfl, c⟩⟩

/-- Validation retains the contracts and the leaves of this particular
decoded program. For example, the two fingerprint loads become a single
equality leaf with the reservation computed from those same contracts. -/
theorem validate_group (p : Program) (bytes : List UInt8) (v : Validated)
    (decoded : decode bytes = some p) (valid : validate bytes = some v) :
    v.contracts = p.contracts ∧ group p.contracts p.code = some v.ops := by
  -- Later checks can reject the grouped program for cost or stack
  -- reasons. On success neither check changes the grouping.
  simp only [validate, decoded, Bind.bind, Option.bind_some] at valid
  split at valid
  · contradiction
  next ops grouped =>
    split at valid
    · contradiction
    split at valid
    · contradiction
    cases valid
    exact ⟨rfl, grouped⟩

/-- When the contract count fits, a successful validation of the
encoding groups exactly the instructions the compiler supplied. -/
theorem validate_encoded (p : Program) (v : Validated) (count : p.contracts.length ≤ 256)
    (valid : validate p.encode = some v) :
    v.contracts = p.contracts ∧ group p.contracts p.code = some v.ops := by
  -- Validation supplies the decoder's length and ordering checks.
  -- The wire round trip then identifies the decoded program with p.
  have decoded : (decode p.encode).isSome := by
    cases h : decode p.encode with
    | none => simp [validate, h] at valid
    | some _ => rfl
  exact validate_group p p.encode v (decode_encode_of_valid p decoded count) valid

/-- The original scalar prefix computation suffices. Substituting the
results of byte operations creates literals, never new scalar loads. -/
def Validated.inputs (p : Validated) : InputShape :=
  requiredInputs (p.ops.map (Leaf.resolve []))

/-- A validated program has a result and the predicted depth on any
total tables. This is a structural claim. Admission below determines
when a host may use that result. -/
theorem Validated.terminates (p : Validated) (f : Facts) (xs : Table) :
    (runLeaves f xs p.ops [] 0).map Prod.snd = some p.peak :=
  (runLeaves_shape f representatives xs [] p.ops [] [] 0 rfl).trans p.shape

/-- Check both budgets, all four table lengths, and finally every
contract in that order. No branch of a Boolean policy handles errors. -/
def Validated.evaluate (p : Validated) (f : FiniteFacts) (xs : Table)
    (steps : Nat) (pairs : UInt64) : Except Error Bool :=
  if steps < p.steps ∨ pairs < p.pairs then .error .budgetExceeded
  else if !(f.covers p.inputs) || p.contracts.any (fun (i, _) => decide (xs.length ≤ i.toNat)) then
    .error .missingInput
  else if p.contracts.all (fun (i, c) => decide (c.accepts (view xs i).length)) then
    -- With complete admitted facts the abstract run guarantees a
    -- result, so extraction needs no default decision or panic case.
    let answer := runLeaves f.total xs p.ops [] 0
    have ok : answer.isSome := by
      have h := p.terminates f.total xs
      change answer.map Prod.snd = some p.peak at h
      exact Option.isSome_map (f := Prod.snd) |>.symm.trans (by rw [h]; rfl)
    .ok (answer.get ok).1
  else .error .lengthMismatch

/-- A successful leaf run leaves exactly its decision on the scalar
stack. Resolving each leaf on the same snapshot erases the peak check
but preserves the value produced by every step. -/
private theorem run_of_leaves (f : Facts) (xs : Table) (ops : List Leaf)
    (s : Stack) (peak : Nat) (b : Bool) (high : Nat)
    (ok : runLeaves f xs ops s peak = some (b, high)) :
    run f (ops.map (Leaf.resolve xs)) s = some [.flag b] := by
  induction ops generalizing s peak with
  | nil =>
    -- The machine only returns a decision from a singleton flag stack.
    cases s with
    | nil => contradiction
    | cons v rest =>
      cases v <;> cases rest <;> simp [runLeaves] at ok
      rw [ok.1]
      rfl
  | cons op rest ih =>
    -- The current step succeeds and the new peak passes its limit.
    -- Apply the suffix argument at the resulting stack and peak.
    simp only [runLeaves, Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨next, stepped, _, _, tail⟩ := ok
    simp only [List.map_cons, run, stepped, Option.bind_some]
    exact ih next _ tail

/-- A Boolean from the finite-input evaluator, including a denial,
is the result of running the resolved leaves on the covered facts. -/
theorem Validated.run_of_evaluate (v : Validated) (f : FiniteFacts) (xs : Table)
    (steps : Nat) (pairs : UInt64) (b : Bool)
    (ok : v.evaluate f xs steps pairs = .ok b) :
    run f.total (v.ops.map (Leaf.resolve xs)) [] = some [.flag b] := by
  -- Only the admitted branch projects a Boolean from the run.
  -- Recover the same decision and peak using the validator's shape proof.
  unfold evaluate at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · obtain ⟨⟨answer, high⟩, result, _⟩ :=
      Option.map_eq_some_iff.mp (v.terminates f.total xs)
    simp [result] at ok
    exact ok ▸ run_of_leaves f.total xs v.ops [] 0 answer high result
  · contradiction

/-- A call produces a decision exactly when the budgets suffice,
every requested scalar is present, and every declared view is present
with a valid length. No hypothesis depends on the decision itself. -/
theorem Validated.admission_iff (p : Validated) (f : FiniteFacts) (xs : Table)
    (steps : Nat) (pairs : UInt64) :
    (p.evaluate f xs steps pairs).isOk = true ↔
      p.steps ≤ steps ∧ p.pairs ≤ pairs ∧ f.covers p.inputs = true ∧
      (∀ row ∈ p.contracts, row.1.toNat < xs.length) ∧
      (∀ row ∈ p.contracts, row.2.accepts (view xs row.1).length) := by
  -- Each condition is independent of the subsequent run. Rewrite
  -- the scans into universal statements over the contract table.
  simp only [evaluate, apply_ite Except.isOk]
  simp [Except.isOk, Except.toBool, UInt64.not_lt, and_assoc]

/-- For every decision, including a denial, grouping preserves the
instruction count and actual logical pair work fits the reservation.
The measured count is independent of the costs stored in the leaves. -/
theorem Validated.accounting (p : Validated) (f : FiniteFacts) (xs : Table)
    (steps : Nat) (pairs : UInt64) (ok : (p.evaluate f xs steps pairs).isOk = true) :
    (p.ops.map Leaf.steps).sum = p.steps ∧
    ∃ n, pairWork p.contracts xs p.ops = some n ∧ n ≤ p.pairs.toNat := by
  obtain ⟨code, built, count, total⟩ := p.counted
  obtain ⟨_, _, _, _, accepted⟩ := (p.admission_iff f xs steps pairs).mp ok
  obtain ⟨size, n, work, bound⟩ := group_counts p.contracts xs accepted code p.ops built
  refine ⟨size.trans count, n, work, ?_⟩
  -- Success excludes overflow. Converting the checked word back
  -- to Nat recovers the same mathematical sum used in group_counts.
  rw [totalCharge_eq] at total
  dsimp only at total
  split at total
  · rename_i fits
    rw [← Option.some.inj total]
    simpa [Nat.mod_eq_of_lt fits] using bound
  · contradiction

end Shikaku.Bytes
