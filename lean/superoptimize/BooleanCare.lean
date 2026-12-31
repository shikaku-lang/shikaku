import Boolean

/-!
# How short can a program be if its caller rules out some inputs?

Suppose a caller clears a word wherever a selection mask is set.
The retained bit X and mask bit Y can never both be true. A program
that selects the endpoint Z when Y is set can now ignore two rows.
Pass the desired truth table as `target` and mark every row where its
answer matters in `care`. The caller must justify each omitted row.

A completion fills in the missing answers. Every program computes a
complete table, even on inputs the caller cannot supply. This lets us
compare against arbitrary programs using just the shortest witness
for each completion in the existing 512-byte table.
-/

set_option autoImplicit false
namespace Superoptimize.Boolean

/-- On each required row the caller observes X. Y is scratch and Z
remains read-only, just as for a fully specified truth table. -/
def ComputesOn (p : List (Fin 18)) (target care : UInt8) : Prop :=
  ∀ x y z, care.toNat.testBit (index x y z) = true →
    (runRow p x y z).1 = target.toNat.testBit (index x y z)

/-- XOR marks disagreements. Intersecting with the required rows must
leave no disagreement. The table contains exactly the even masks. -/
private def candidates (target care : UInt8) : List (List (Fin 18)) :=
  (List.range 128).filterMap fun i =>
    let m := UInt8.ofNat (2 * i)
    if (m ^^^ target) &&& care = 0 then lookup m else none

/-- A left-to-right minimum keeps the first shortest witness, so ties
favor the lowest numeric completion. The Rust loop keeps only this
running minimum. -/
def lookupCare (target care : UInt8) : Option (List (Fin 18)) :=
  (candidates target care).minOn? List.length

/-- The packed test succeeds exactly when the individual executions
on required rows have the requested result. -/
theorem computesOn_iff (p : List (Fin 18)) (target care : UInt8) :
    ComputesOn p target care ↔ ((run p).1 ^^^ target) &&& care = 0 := by
  -- A disagreement survives precisely when its care bit is set.
  have bit (a b c : Bool) : ((a ^^ b) && c) = false ↔ (c = true → a = b) := by
    cases a <;> cases b <;> cases c <;> decide
  constructor
  · intro h
    -- Every bit of the packed byte is one of the eight executions.
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have rows : ∀ k : Fin 8, ∃ x y z, index x y z = k.val := by decide
    obtain ⟨x, y, z, hr⟩ := rows ⟨i, hi⟩
    change index x y z = i at hr
    simp only [BitVec.getLsbD, UInt8.toNat_toBitVec, UInt8.toNat_zero, Nat.zero_testBit,
      UInt8.toNat_and, UInt8.toNat_xor, Nat.testBit_and, Nat.testBit_xor, ← hr, run_row, bit]
    exact h x y z
  · intro h x y z
    -- Read just the bit for this input from the packed equality.
    have eq := congrArg (fun b : UInt8 => b.toNat.testBit (index x y z)) h
    simpa only [UInt8.toNat_zero, Nat.zero_testBit, UInt8.toNat_and, UInt8.toNat_xor,
      Nat.testBit_and, Nat.testBit_xor, run_row, bit] using eq

/-- Every feasible program has a representative in the filtered table
at most as long. The program itself need not fit the packed format. -/
private theorem covers {q : List (Fin 18)} {target care : UInt8}
    (hq : ComputesOn q target care) :
    ∃ p ∈ candidates target care, p.length ≤ q.length := by
  -- Run the competitor on all rows to recover its completion. The
  -- all-zero input stays zero, so dividing the mask by two is exact.
  let m := (run q).1
  have even : m.toNat % 2 = 0 := preserves_zero q
  have bound := m.toNat_lt
  obtain ⟨p, hp, _, cost⟩ := witness m even
  refine ⟨p, List.mem_filterMap.mpr ⟨m.toNat / 2, List.mem_range.mpr (by omega), ?_⟩,
    Nat.le_trans (Nat.le_of_eq cost) (lower_bound q)⟩

  -- The competitor meets the specification, so the filter retains
  -- the witness for this very completion.
  rw [show 2 * (m.toNat / 2) = m.toNat by omega, UInt8.ofNat_toNat]
  exact (ite_eq_left ((computesOn_iff q target care).mp hq)).trans hp

/-- Failure rules out every program. Success guarantees agreement on
all required rows and minimal length among programs satisfying them. -/
theorem optimalCare (target care : UInt8) :
    match lookupCare target care with
    | none => ∀ q, ¬ComputesOn q target care
    | some p => ComputesOn p target care ∧ ∀ q, ComputesOn q target care → p.length ≤ q.length := by
  unfold lookupCare
  cases hs : (candidates target care).minOn? List.length with
  | none =>
    -- Even a single competitor would put a witness in the search.
    intro q hq
    obtain ⟨_, h, _⟩ := covers hq
    have found := List.isSome_minOn?_of_mem (f := List.length) h
    simp [hs] at found
  | some p =>
    constructor
    · -- The winner passed the filter, and the exact-table theorem
      -- identifies the output of the decoded instructions.
      obtain ⟨i, _, h⟩ := List.mem_filterMap.mp (List.minOn?_mem hs)
      dsimp only at h
      split at h
      · rename_i ok
        have spec := optimal (UInt8.ofNat (2 * i))
        rw [h] at spec
        rw [computesOn_iff, (computes_iff _ _).mp spec.1]
        exact ok
      · contradiction
    · -- Compare the winner with the shortest representative of q,
      -- then compare that representative with q itself.
      intro q hq
      obtain ⟨_, h, cost⟩ := covers hq
      rw [← List.minOn_eq_of_minOn?_eq_some hs]
      exact Nat.le_trans (List.apply_minOn_le_of_mem h) cost

/-- info: 'Superoptimize.Boolean.optimalCare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms optimalCare

/-! ## Which inputs can reach the saturation blend? -/

/-- A suffix receives the retained bits in X, the mask in Y, and the
saturation endpoint in Z. The caller has already cleared X under Y. -/
def FinishesBlend (p : List (Fin 18)) : Prop :=
  ∀ word limit mask, (runRow p (word && !mask) mask limit).1 = if mask then limit else word

/-- Selecting Z when Y is true sets rows 6 and 7. Retaining X when Y
is false sets rows 1 and 5, giving target 0xe2. The prefix excludes
exactly rows 3 and 7 (X and Y both true), leaving care mask 0x77. -/
theorem finishesBlend_iff (p : List (Fin 18)) :
    FinishesBlend p ↔ ComputesOn p 0xe2 0x77 := by
  -- On a required row, clearing X under Y changes nothing. Hence we
  -- can reconstruct an original input by choosing the word bit to be X.
  have image : ∀ x y z, (0x77 : UInt8).toNat.testBit (index x y z) = true ↔
      (x && !y) = x := by decide
  have target : ∀ x y z, (0xe2 : UInt8).toNat.testBit (index x y z) =
      if y then z else x := by decide
  constructor
  · intro h x y z required
    have eq := h x z y
    rw [(image x y z).mp required] at eq
    rw [target, eq]

  -- Conversely the prefix always supplies a required row. Selecting
  -- with the same mask hides any word bit the prefix cleared.
  · intro h word limit mask
    have required := (image (word && !mask) mask limit).mpr (by cases mask <;> simp)
    rw [h _ _ _ required, target]
    cases mask <;> simp

/-- The two-update XOR blend wins the tie with OR (0xea). No shorter
suffix works even if we ignore all unreachable rows. This cost excludes
the operation that clears the word under the mask. -/
theorem blendOptimal : ∃ p, lookupCare 0xe2 0x77 = some p ∧ lookup 0x6a = some p ∧
    p.length = 2 ∧ FinishesBlend p ∧ ∀ q, FinishesBlend q → p.length ≤ q.length := by
  -- Check the tie break on the actual table, then apply the general
  -- bound to every competitor under the caller's original contract.
  have winner : lookupCare 0xe2 0x77 = lookup 0x6a := by decide +kernel
  obtain ⟨p, hp, len, _⟩ := blend
  have spec := optimalCare 0xe2 0x77
  rw [winner, hp] at spec
  exact ⟨p, winner.trans hp, hp, len, (finishesBlend_iff p).mpr spec.1,
    fun q hq => spec.2 q ((finishesBlend_iff q).mp hq)⟩

/-- info: 'Superoptimize.Boolean.blendOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blendOptimal

end Superoptimize.Boolean
