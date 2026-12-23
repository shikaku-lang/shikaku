import Std

/-!
# Does a match cover the declared variants exactly once?

For `Caveat { ReadOnly, ExpiresAt(Timestamp) }`, the arm names
`[ExpiresAt, ReadOnly]` cover both cases, but `[ReadOnly, ReadOnly]`
does not. Use the same check for the host's selector order and the
original arm list, before looking up bodies by name. The declaration
checker separately ensures the variant names are unique.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- Start with every variant pending. Remove one name per arm, leaving
any omissions in declaration order. Consult the original declaration
only on failure to distinguish an unknown name from a repeated one. -/
private def consume (declared pending : List String) : List String → Except String Unit
  | [] =>
    if pending.isEmpty then .ok ()
    else .error s!"missing variants: {String.intercalate ", " pending}"
  | key :: rest =>
    if pending.contains key then consume declared (pending.erase key) rest
    else if declared.contains key then .error s!"duplicate variant '{key}'"
    else .error s!"unknown variant '{key}'"

/-- The remaining names can occur in any order, with exactly their
pending multiplicities. The list `declared` affects only diagnostics. -/
private theorem consume_iff (declared pending supplied : List String) :
    consume declared pending supplied = .ok () ↔ supplied.Perm pending := by
  induction supplied generalizing pending with
  | nil =>
    -- With no more arms, success and permutation both require no
    -- remaining variants.
    cases pending <;> simp [consume]
  | cons key rest ih =>
    by_cases found : key ∈ pending
    · -- Move the current name to the front of the pending list. The
      -- induction hypothesis compares the tails after removing it.
      have move := List.perm_cons_erase found
      have present : pending.contains key = true := by simpa using found
      simp only [consume, present, ite_true, ih]
      constructor
      · intro p
        exact (p.cons key).trans move.symm
      · intro p
        exact (p.trans move).cons_inv
    · -- A name outside the pending list causes an immediate error.
      -- A permutation would put that very name back in pending.
      have absent : pending.contains key = false := by simpa using found
      have impossible : ¬ (key :: rest).Perm pending :=
        fun p => found (p.mem_iff.mp List.mem_cons_self)
      simp only [consume, absent, Bool.false_eq_true, ite_false, impossible]
      split <;> simp

/-- Check every name exactly once against the original declaration.
The caller supplies the variant names in source order, including any
duplicates, not a map that might have silently discarded earlier arms. -/
def checkCoverage (variants supplied : List String) : Except String Unit :=
  consume variants variants supplied

/-- The check accepts all reorderings and only reorderings. -/
theorem checkCoverage_iff (variants supplied : List String) :
    checkCoverage variants supplied = .ok () ↔ supplied.Perm variants :=
  consume_iff variants variants supplied

/-- When the declared names are unique, a successful check covers them
all and cannot have accepted two arms for the same variant. -/
theorem checkCoverage_correct (variants supplied : List String) (unique : variants.Nodup)
    (ok : checkCoverage variants supplied = .ok ()) :
    supplied.Perm variants ∧ supplied.Nodup := by
  -- A permutation preserves the number of occurrences of every name,
  -- so uniqueness transfers from the declaration to the source arms.
  have p := (checkCoverage_iff variants supplied).mp ok
  exact ⟨p, p.nodup_iff.mpr unique⟩

end Shikaku.Surface
