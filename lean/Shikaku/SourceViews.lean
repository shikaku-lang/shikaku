import Shikaku.PatternProof

/-!
# Which bytes does the source evaluator see?

In the [frame policy](../../examples/frame.shk), the host supplies
`01 20 24 00 91 FF` in byte slot 0. Recognition binds `body` to
`00 91`. Both evaluators must then compute 2 for `len(body)`.

The source keeps a proof of the contract beside each view. The VM
uses a flat table with temporary slots for recognized fields. Compare
their contents at every declared or captured slot before resolving
the policy into a scalar expression. Gaps can contain arbitrary data.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- Each iteration installs a view at its slot. Later writes to the
same slot must carry the same data. Unwritten slots keep their values
from the initial table, even across the second loop over captures. -/
private theorem install {α : Type} {rows : List (UInt8 × α)} {init : Views}
    {step : UInt8 × α → Views → Except Bytes.Error (ForInStep Views)}
    {result : Except Bytes.Error Views} (loop : forIn rows init step = result)
    (data : UInt8 → List UInt8)
    (put : ∀ row ∈ rows, ∀ table, ∃ v : Admitted,
      step row table = .ok (.yield ((row.1, v) :: table)) ∧ v.view.data = data row.1) :
    ∃ table : Views, result = .ok table ∧
      (∀ i ∈ rows.map Prod.fst, ∃ v : Admitted,
        table.lookup i = some v ∧ v.view.data = data i) ∧
      (∀ i ∉ rows.map Prod.fst, table.lookup i = init.lookup i) := by
  subst result
  induction rows generalizing init with
  | nil => exact ⟨init, rfl, by simp, fun _ _ => rfl⟩
  | cons row rows ih =>
    -- The tail starts with the first view already installed. Its
    -- invariant applies to this larger initial table too.
    obtain ⟨v, done, same⟩ := put row (by simp) init
    obtain ⟨table, rest, read, unchanged⟩ := ih (init := (row.1, v) :: init)
      (fun r hr => put r (List.mem_cons_of_mem _ hr))

    -- Read a written slot from the tail if possible. Otherwise the
    -- first write survives. An absent slot skips every write.
    refine ⟨table, ?_, ?_, ?_⟩
    · rw [List.forIn_cons, done]
      exact rest
    · intro i mem
      by_cases later : i ∈ rows.map Prod.fst
      · exact read i later
      · have equal : i = row.1 := by simpa [later] using mem
        exact ⟨v, by rw [unchanged i later, equal]; simp, equal.symm ▸ same⟩
    · intro i absent
      simp only [List.map_cons, List.mem_cons, not_or] at absent
      rw [unchanged i absent.2]
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr absent.1]

/-- The coverage pass checks all declared indices, allowing gaps. -/
private theorem coverage (entry : Checked) (xs : Bytes.Table) :
    entry.contracts.any (fun row => decide (xs.length ≤ row.1.toNat)) = false ↔
      ∀ row ∈ entry.contracts, row.1.toNat < xs.length := by
  simp

/-- A missing slot takes precedence over a bad length, even when
the bad length belongs to an earlier row. -/
theorem eval_missing (entry : Checked) (f : FiniteFacts) (xs : Bytes.Table)
    (missing : ¬ ∀ row ∈ entry.contracts, row.1.toNat < xs.length) :
    entry.eval f.total xs = .error .missingInput := by
  have absent := mt (coverage entry xs).mp missing
  rw [Bool.not_eq_false] at absent
  simp only [Checked.eval, Checked.specializeBytes, admitViews, absent, ite_true]
  rfl

/-- Once all declared slots are present, a length mismatch stops
admission before recognition can inspect any bytes. -/
theorem eval_length (entry : Checked) (f : FiniteFacts) (xs : Bytes.Table)
    (covered : ∀ row ∈ entry.contracts, row.1.toNat < xs.length)
    (bad : ¬ ∀ row ∈ entry.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length) :
    entry.eval f.total xs = .error .lengthMismatch := by
  have mismatch : admitViews entry xs = .error .lengthMismatch := by
    simp only [admitViews, (coverage entry xs).mpr covered, Bool.false_eq_true,
      ite_false, bind_pure]

    -- An invalid row rejects the input no matter which views the
    -- earlier rows installed. Generalize the accumulator accordingly.
    generalize ([] : Views) = init
    generalize entry.contracts = rows at covered bad ⊢
    induction rows generalizing init with
    | nil => simp at bad
    | cons row rows ih =>
      -- The head slot exists. If its length fits, some later row
      -- must still fail, so the tail rejects the extended table.
      obtain ⟨i, c⟩ := row
      simp only [List.forall_mem_cons] at covered bad
      have found := List.getElem?_eq_getElem covered.1
      simp only [found, Option.getD_some] at bad
      rw [List.forIn_cons]
      by_cases valid : c.accepts (xs[i.toNat]'covered.1).length
      · simp only [found, Bytes.admit, valid, ↓reduceDIte]
        exact ih _ covered.2 (fun rest => bad ⟨valid, rest⟩)
      · simp only [found, Bytes.admit, valid, ↓reduceDIte]
        rfl
  unfold Checked.eval Checked.specializeBytes
  rw [mismatch]
  rfl

/-- Host coverage rules out missing inputs before checking the
individual lengths. Every row then admits the bytes at its index. -/
private theorem admit_host (entry : Checked) (xs : Bytes.Table)
    (covered : ∀ row ∈ entry.contracts, row.1.toNat < xs.length)
    (accepted : ∀ row ∈ entry.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length) :
    ∃ table : Views, admitViews entry xs = .ok table ∧
      ∀ i ∈ entry.contracts.map Prod.fst, ∃ v : Admitted,
        table.lookup i = some v ∧ v.view.data = xs[i.toNat]?.getD [] := by
  simp only [admitViews, (coverage entry xs).mpr covered, Bool.false_eq_true,
    ite_false, bind_pure]

  -- Apply the loop invariant to the actual admission code. Coverage
  -- ensures that even an empty view comes from a present slot.
  generalize loop : (forIn entry.contracts ([] : Views) _ : Except Bytes.Error Views) = result
  obtain ⟨table, done, read, _⟩ := install loop (fun i => xs[i.toNat]?.getD []) (by
    rintro ⟨i, c⟩ hr table
    have valid := accepted _ hr
    have found := List.getElem?_eq_getElem (covered _ hr)
    simp only [found, Option.getD_some] at valid
    exact ⟨⟨c, ⟨_, valid⟩⟩, by simp [found, Bytes.admit, valid]; rfl,
      by simp [found]⟩)
  exact ⟨table, done, read⟩

/-- Unique capture slots make the first match in the VM overlay
agree with the source loop, which prepends each new view. -/
theorem capture_lookup (rows : List (UInt8 × List UInt8))
    (unique : (rows.map Prod.fst).Nodup) (i : UInt8) (bytes : List UInt8)
    (mem : (i, bytes) ∈ rows) : rows.lookup i = some bytes := by
  -- Split at the binding. Distinct keys exclude i from the prefix,
  -- so lookup cannot stop short of this row.
  obtain ⟨left, right, split⟩ := List.append_of_mem mem
  rw [split, List.map_append] at unique
  refine List.lookup_eq_some_iff.mpr ⟨left, right, split, ?_⟩
  intro row hr
  exact bne_iff_ne.mpr ((List.nodup_append.mp unique).2.2 _
    (List.mem_map_of_mem hr) i (by simp)).symm

/-- Host admission precedes recognition. A failed match then rejects
the whole invocation before any Boolean operation can run. -/
theorem eval_unrecognized (entry : Checked) (f : FiniteFacts) (xs : Bytes.Table)
    (covered : ∀ row ∈ entry.contracts, row.1.toNat < xs.length)
    (accepted : ∀ row ∈ entry.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length)
    (recog : Pattern.recognize entry.patterns xs = none) :
    entry.eval f.total xs = .error .recognition := by
  obtain ⟨_, done, _⟩ := admit_host entry xs covered accepted
  unfold Checked.eval Checked.specializeBytes
  rw [done, recog]
  rfl

/-- Successful recognition produces one table that agrees with the VM
at every host or local byte slot. Resolving the plan on that table
leaves the same scalar decision on the captured facts. -/
theorem eval_views (entry : Checked) (f : FiniteFacts) (xs : Bytes.Table)
    (c : Pattern.Captures)
    (covered : ∀ row ∈ entry.contracts, row.1.toNat < xs.length)
    (accepted : ∀ row ∈ entry.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length)
    (recog : Pattern.recognize entry.patterns xs = some c)
    (unique : (c.views.map Prod.fst).Nodup)
    (short : ∀ row ∈ c.views, row.2.length < 2 ^ 64) :
    ∃ table : Views,
      (∀ i : UInt8, i ∈ entry.contracts.map Prod.fst ∨ i ∈ c.views.map Prod.fst →
        ∃ v : Admitted, table.lookup i = some v ∧
          v.view.data = ((c.table xs)[i.toNat]?.getD [])) ∧
      ∀ e, resolvePlan table entry.body = .ok e →
        entry.eval f.total xs =
          .ok ((Widths.protect entry.widths (guardPolicy entry.guards e)).eval (c.facts f).total) := by
  obtain ⟨init, done, host⟩ := admit_host entry xs covered accepted
  simp only [Checked.eval, Checked.specializeBytes, done, recog, Bind.bind, Except.bind]

  -- Each local's actual length fits in a word, so its exact contract
  -- admits the full bytes, including a possibly empty remainder.
  generalize loop : (forIn c.views init _ : Except Bytes.Error Views) = result
  obtain ⟨table, ready, locals, unchanged⟩ := install loop
      (fun i => (c.table xs)[i.toNat]?.getD []) (by
    rintro ⟨i, bytes⟩ hr table
    have small : bytes.length < 2 ^ 64 := short _ hr
    have valid : (Bytes.Contract.exact bytes.length.toUInt64).accepts bytes.length := by
      simp [Bytes.Contract.accepts, Nat.mod_eq_of_lt small]
    refine ⟨⟨_, ⟨_, valid⟩⟩, ?_, ?_⟩
    · simp [Bytes.admit, valid]
      rfl
    · simp [Pattern.Captures.table, Pattern.overlay_lookup, capture_lookup _ unique _ _ hr])

  -- An index outside the captures reads the original host bytes.
  refine ⟨table, ?_, ?_⟩
  · intro i mem
    by_cases bound : i ∈ c.views.map Prod.fst
    · exact locals i bound
    obtain ⟨v, found, same⟩ := host i (mem.resolve_right bound)
    have missing : c.views.lookup i = none := List.lookup_eq_none_iff.mpr
      fun row hr => bne_iff_ne.mpr fun eq => bound (List.mem_map.mpr ⟨row, hr, eq.symm⟩)
    exact ⟨v, (unchanged i bound).trans found, by
      simp [Pattern.Captures.table, Pattern.overlay_lookup, missing, same]⟩

  -- Substituting words in the source and overlaying them on the VM's
  -- total facts agree, including the fast path with no word bindings.
  · intro e resolved
    simp only [ready, resolved, Except.map, Pure.pure, Except.pure, Except.ok.injEq]
    rw [Pattern.Captures.total]
    split
    · rename_i empty
      rw [List.isEmpty_iff.mp empty]
      rfl
    · exact Pattern.substitute_eval _ _ _

end Shikaku.Surface
