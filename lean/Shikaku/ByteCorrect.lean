import Shikaku.ByteLower
import Shikaku.PatternKeys
import Shikaku.SourceViews

/-!
# Does the file decide what the checked entry says?

An empty upload can be a valid input with length zero. A missing
upload is an error. A [frame](../../examples/frame.shk) with a bad tag
fails recognition before the decision. Compare the result of the
[Lean VM](ByteVM.lean) with [reference evaluation](Surface/Plan.lean)
on the same finite inputs, including these distinctions.

The VM checks budgets and scalar coverage before consulting the byte
table. The source takes total scalar facts and has no budgets. Keep
those two checks explicit, so the comparison applies to every call.
The starting point is a successful frontend result. This does not
verify parsing, elaboration, or the Rust interpreter.
-/

set_option autoImplicit false

namespace Shikaku

open Surface

-- The source and VM both check coverage before inspecting any length.
-- Turn their Boolean scans into propositions over the same host rows.
private theorem missing_iff (rows : List (UInt8 × Bytes.Contract)) (xs : Bytes.Table) :
    rows.any (fun (i, _) => decide (xs.length ≤ i.toNat)) = true ↔
      ¬ ∀ row ∈ rows, row.1.toNat < xs.length := by
  simp

private theorem lengths_iff (rows : List (UInt8 × Bytes.Contract)) (xs : Bytes.Table) :
    rows.all (fun (i, c) => decide (c.accepts (xs[i.toNat]?.getD []).length)) = true ↔
      ∀ row ∈ rows, row.2.accepts (xs[row.1.toNat]?.getD []).length := by
  simp

-- Use admission to obtain a result, then identify it. The instruction
-- equality from lower_correct lets the scalar compiler theorem do all
-- the reasoning about the stack. It applies equally to true and false.
private theorem decision (entry : Checked) (f : FiniteFacts) (xs : Bytes.Table)
    (v : Bytes.Validated) (steps : Nat) (pairs : UInt64)
    {rows : List (UInt8 × Bytes.Contract)} {table : Views}
    (same : Bytes.SameViews rows xs table)
    (grouped : Bytes.group rows (Bytes.lower entry).code = some v.ops)
    (admitted : (v.evaluate f xs steps pairs).isOk)
    {result : Except Bytes.Error Bool}
    (reference : ∀ e, resolvePlan table entry.body = .ok e →
      result = .ok ((Widths.protect entry.widths (guardPolicy entry.guards e)).eval f.total)) :
    v.evaluate f xs steps pairs = result := by
  obtain ⟨e, resolved, code⟩ := Bytes.lower_correct entry same grouped
  rw [reference e resolved]
  cases ok : v.evaluate f xs steps pairs with
  | error => rw [ok] at admitted; contradiction
  | ok b =>
    have run := v.run_of_evaluate f xs steps pairs b ok
    rw [code, emit_correct] at run
    simpa [Shikaku.run, pack] using run.symm

namespace Bytes

/-- Marker 02 preserves the checked host contracts and the source
outcome. The two outer checks give the VM's error precedence when
several inputs or resources are missing at once. -/
def Preserves (entry : Checked) (bytes : List UInt8) : Prop :=
  ∃ v, validate bytes = some v ∧ v.contracts = entry.contracts ∧
    ∀ f xs steps pairs, v.evaluate f xs steps pairs =
      if steps < v.steps ∨ pairs < v.pairs then .error .budgetExceeded
      else if !(f.covers v.inputs) then .error .missingInput
      else entry.eval f.total xs

-- The assembler bounds the row count before writing its two bytes.
-- Validation of that encoding therefore recovers the original program.
private theorem assembled (p : Program) (bytes : List UInt8)
    (built : assemble p = .ok bytes) :
    ∃ v, validate bytes = some v ∧ v.contracts = p.contracts ∧
      group p.contracts p.code = some v.ops := by
  obtain ⟨v, valid⟩ := Option.isSome_iff_exists.mp (assemble_valid p bytes built)
  refine ⟨v, valid, ?_⟩
  unfold assemble at built
  split at built
  · contradiction
  split at built
  · contradiction
  next limits =>
    simp at limits
    simp only at built
    split at built
    · cases built
      exact validate_encoded p v limits.1 valid
    · contradiction

/-- Lowering without splits, encoding, and independent validation
preserve the source result on every finite snapshot. -/
theorem assemble_correct (entry : Checked) (bytes : List UInt8)
    (plain : entry.patterns = []) (built : assemble (lower entry) = .ok bytes) :
    Preserves entry bytes := by
  obtain ⟨v, valid, hosts, grouped⟩ := assembled _ _ built
  change v.contracts = entry.contracts at hosts
  refine ⟨v, valid, hosts, fun f xs steps pairs => ?_⟩
  -- Eliminate failures in the order observed by the host. If a scalar
  -- table is short, no extension to total facts can repair that call.
  split
  · rename_i low
    simp [Validated.evaluate, low]
  rename_i enough
  split
  · rename_i absent
    simp only [Validated.evaluate, ite_eq_right enough, absent, Bool.true_or, ite_true]
  rename_i supplied
  have scalar : f.covers v.inputs = true := by simpa using supplied

  -- A missing slot cannot stand for an empty view. Test every index
  -- before considering a bad length in any row.
  by_cases covered : ∀ row ∈ entry.contracts, row.1.toNat < xs.length
  case neg =>
    rw [eval_missing entry f xs covered]
    simp only [Validated.evaluate, ite_eq_right enough, hosts,
      (missing_iff _ _).mpr covered, Bool.or_true, ite_true]
  by_cases accepted : ∀ row ∈ entry.contracts,
      row.2.accepts (xs[row.1.toNat]?.getD []).length
  case neg =>
    rw [eval_length entry f xs covered accepted]
    have lengths := mt (lengths_iff entry.contracts xs).mp accepted
    have present := mt (missing_iff entry.contracts xs).mp (fun h => h covered)
    simp only [Validated.evaluate, ite_eq_right enough, scalar, Bool.not_true, Bool.false_or,
      hosts, ite_eq_right present]
    exact ite_eq_right lengths

  -- Empty recognition leaves host facts unchanged at every address,
  -- even if the VM overlay pads the underlying lists.
  have recog : Pattern.recognize entry.patterns xs = some {} := by rw [plain]; rfl
  obtain ⟨table, read, ref⟩ := eval_views entry f xs {} covered accepted recog (by simp) (by simp)
  have same : SameViews entry.contracts xs table := by
    intro i mem
    simpa [Pattern.Captures.table, Pattern.overlay_lookup] using read i (.inl mem)

  -- Having discharged every admission check, use the scalar proof
  -- on the original host facts with the empty substitution removed.
  apply decision entry f xs v steps pairs same grouped
  · exact (v.admission_iff f xs steps pairs).mpr
      ⟨by omega, UInt64.not_lt.mp (not_or.mp enough).2, scalar,
        hosts.symm ▸ covered, hosts.symm ▸ accepted⟩
  · simpa only [Pattern.Captures.total, List.lookup_nil] using ref

end Bytes

namespace Pattern

-- Every slot of the temporary word and view banks exists, since both
-- overlays have 256 elements. Flag and identifier loads still depend on
-- the host. Their requirements are unchanged by removing local words.
private theorem covers_body (v : Validated) (f : FiniteFacts) (c : Captures)
    (enough : f.covers v.inputs) : (c.facts f).covers v.body.inputs := by
  rw [Validated.inputs, hostInputs, requirements_iff] at enough
  rw [Bytes.Validated.inputs, requirements_iff]
  intro op mem
  obtain ⟨leaf, member, rfl⟩ := List.mem_map.mp mem
  have present := enough _ (List.mem_map_of_mem member)
  cases eq : leaf.resolve [] <;> rw [eq] at present <;> try exact present
  case word i =>
    simp only [FiniteFacts.present, Captures.facts, overlay_lookup, Option.isSome_some]

/-- Marker 03 preserves the host contracts and split list. A call
checks one more budget for field reads. All later outcomes, including
a failed literal match, agree with checked source evaluation. -/
def Preserves (entry : Checked) (bytes : List UInt8) : Prop :=
  ∃ v, validate bytes = some v ∧ v.contracts = entry.contracts ∧
    v.splits = entry.patterns ∧
    ∀ f xs steps pairs reads, v.evaluate f xs steps pairs reads =
      if steps < v.steps ∨ pairs < v.pairs ∨ reads < v.reads then .error .budgetExceeded
      else if !(f.covers v.inputs) then .error .missingInput
      else entry.eval f.total xs

-- After the split prefix, the linker validates a marker 02 program.
-- Its header interleaves host and local rows by address. Sorting
-- preserves membership and the count of distinct byte addresses.
private def rows (entry : Checked) (layout : Layout) :=
  (entry.contracts ++ layout.views).mergeSort fun a b => a.1 <= b.1

private theorem linked (entry : Checked) (bytes : List UInt8) (v : Validated)
    (valid : validate bytes = some v) (hosts : v.contracts = entry.contracts)
    (checked : check entry.contracts entry.patterns = .ok v.layout)
    (body : Bytes.validate (decisionBytes entry.contracts v.layout
      ((Bytes.lower entry).code.flatMap Bytes.Instr.encode)) = some v.body) :
    v.body.contracts = rows entry v.layout ∧
      Bytes.group (rows entry v.layout) (Bytes.lower entry).code = some v.body.ops := by
  apply Bytes.validate_encoded ⟨rows entry v.layout, (Bytes.lower entry).code⟩ v.body
  · have ordered := validate_ordered bytes v valid
    rw [hosts] at ordered
    simpa [rows] using check_length ordered checked
  · simpa only [decisionBytes, rows, Bytes.Program.encode, List.flatMap_nil, List.append_nil]
      using body

-- A successful split is enough to supply the body's extra byte rows.
-- Every capture has the checked length, and every local address is
-- present even when its view is empty. No decision is assumed here.
private theorem recognized (entry : Checked) (v : Validated)
    (checked : check entry.contracts entry.patterns = .ok v.layout)
    (contracts : v.body.contracts = rows entry v.layout)
    (grouped : Bytes.group (rows entry v.layout) (Bytes.lower entry).code = some v.body.ops)
    (f : FiniteFacts) (xs : Bytes.Table) (c : Captures)
    (scalar : f.covers v.inputs)
    (covered : ∀ row ∈ entry.contracts, row.1.toNat < xs.length)
    (accepted : ∀ row ∈ entry.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length)
    (recog : recognize entry.patterns xs = some c) :
    v.body.evaluate (c.facts f) (c.table xs) v.body.steps v.pairs = entry.eval f.total xs := by
  -- Source admission installs the same views. The checker and reader
  -- visit the suffix and remainder in different orders, so use the
  -- permutation of captured keys to locate any particular slot.
  obtain ⟨unique, perm, _, small⟩ := recognize_keys checked recog
  obtain ⟨table, read, ref⟩ := eval_views entry f xs c covered accepted recog unique small
  have same : Bytes.SameViews (rows entry v.layout) (c.table xs) table := by
    intro i mem
    apply read i
    rw [perm.mem_iff, ← List.mem_append, ← List.map_append]
    exact ((List.mergeSort_perm _ _).map Prod.fst).mem_iff.mp mem

  -- Only scalar and view coverage and the inferred lengths remain.
  -- The outer call supplies the body's full steps and pair charges.
  apply decision entry _ _ v.body _ _ same grouped _ ref
  apply (v.body.admission_iff _ _ _ _).mpr
  refine ⟨Nat.le_refl _, UInt64.le_refl _, covers_body v f c scalar, ?_, ?_⟩
  · intro row _
    simpa [Captures.table, overlay] using row.1.toNat_lt
  · rw [contracts]
    have lengths := recognize_lengths checked recog covered accepted
    exact fun row mem => lengths row (List.mem_mergeSort.mp mem)

/-- Assembly of a decision with splits preserves the entire outcome.
In particular, no check on a derived view can introduce an extra
error between a successful match and the Boolean decision. -/
theorem assemble_correct (entry : Checked) (bytes : List UInt8)
    (built : assemble (Bytes.lower entry) entry.patterns = .ok bytes) :
    Preserves entry bytes := by
  obtain ⟨v, valid, hosts, splits, body⟩ := assemble_valid _ _ _ built
  change v.contracts = entry.contracts at hosts
  have checked := v.checked
  rw [hosts, splits] at checked
  obtain ⟨contracts, grouped⟩ := linked entry bytes v valid hosts checked body
  refine ⟨v, valid, hosts, splits, fun f xs steps pairs reads => ?_⟩

  -- Before matching, both evaluators must see all the host slots
  -- with their declared lengths. These checks include unused rows.
  unfold Validated.evaluate
  rw [hosts, splits]
  split
  · rfl
  split
  · rename_i absent
    rw [Bool.or_eq_true, missing_iff] at absent
    rcases absent with scalar | missing
    · rw [ite_eq_left scalar]
    · rw [eval_missing entry f xs missing, ite_self]
  next present =>
    rw [Bool.or_eq_true, missing_iff, not_or, Decidable.not_not] at present
    rw [ite_eq_right present.1]
    split
    · rename_i lengths
      have accepted := (lengths_iff _ _).mp lengths
      -- A mismatch rejects the entire call. On a match, compare the
      -- original plan to the separately validated decision program.
      cases matchResult : recognize entry.patterns xs with
      | none => exact (eval_unrecognized entry f xs present.2 accepted matchResult).symm
      | some c =>
        exact recognized entry v checked contracts grouped f xs c (by simpa using present.1)
          present.2 accepted matchResult
    · rename_i lengths
      exact (eval_length entry f xs present.2 (mt (lengths_iff _ _).mpr lengths)).symm

end Pattern

/-- The driver selects marker 02 for plain byte inputs and marker 03
when the entry also has splits. Each branch states agreement for the
budgets and error checks of its own format. -/
def PreservesBytes (entry : Checked) (bytes : List UInt8) : Prop :=
  if entry.patterns.isEmpty then Bytes.Preserves entry bytes
  else Pattern.Preserves entry bytes

/-- For named syntax, the reference includes exactly the selector and
width guards installed by the frontend. An unused byte declaration
still selects a byte format and imposes its contract. -/
theorem compileProgram_named_bytes (source : String) (entry : Checked) (bytes : List UInt8)
    (named : Parser.isNamed source = true) (checked : checkNamed source = .ok entry)
    (hosts : entry.contracts.isEmpty = false) (ok : compileProgram source = .ok bytes) :
    PreservesBytes entry bytes := by
  -- A successful call passed the source-size limit. Dispatch on the
  -- same checked split list the compiler used to choose the format.
  by_cases size : source.utf8ByteSize > 65536
  · simp [compileProgram, size, Bind.bind, Except.bind] at ok
  simp only [compileProgram, size, named, checked, hosts, Bind.bind, Except.bind,
    Bool.false_eq_true, ite_true, ite_false] at ok
  unfold PreservesBytes
  split
  · rename_i plain
    rw [ite_eq_left plain] at ok
    exact Bytes.assemble_correct entry bytes (by simpa using plain) ok
  · rename_i patterns
    rw [ite_eq_right patterns] at ok
    exact Pattern.assemble_correct entry bytes ok

/-- Core syntax spells out the guards in the body. Its reference
entry needs neither additional checks nor a named host interface. -/
def Surface.Checked.ofCore (contracts : List (UInt8 × Bytes.Contract)) (body : Plan)
    (splits : List Pattern.Split) : Checked :=
  { inputs := ⟨"core", [], [], []⟩, contracts, widths := [], guards := [], body, patterns := splits }

/-- Core and named programs use the same proof. With empty guard
lists the general lowering reduces to lowerCore by definition. -/
theorem compileProgram_core_bytes (source : String) (contracts : List (UInt8 × Bytes.Contract))
    (body : Plan) (splits : List Pattern.Split) (bytes : List UInt8)
    (core : Parser.isNamed source = false)
    (parsed : Parser.parseProgram source = .ok (contracts, body, splits))
    (byteFormat : (contracts.isEmpty && splits.isEmpty) = false)
    (ok : compileProgram source = .ok bytes) :
    PreservesBytes (Checked.ofCore contracts body splits) bytes := by
  by_cases size : source.utf8ByteSize > 65536
  · simp [compileProgram, size, Bind.bind, Except.bind] at ok
  simp only [compileProgram, size, core, parsed, byteFormat, Bind.bind, Except.bind,
    Bool.false_eq_true, ite_false] at ok
  unfold PreservesBytes
  change (if splits.isEmpty then _ else _)
  split
  · rename_i plain
    rw [ite_eq_left plain] at ok
    refine Bytes.assemble_correct (Checked.ofCore contracts body splits) bytes ?_ ok
    simpa [Checked.ofCore] using plain
  · rename_i patterns
    rw [ite_eq_right patterns] at ok
    exact Pattern.assemble_correct _ _ ok

end Shikaku
