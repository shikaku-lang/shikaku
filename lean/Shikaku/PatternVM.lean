import Shikaku.ByteVM
import Shikaku.PatternCost
import Shikaku.PatternEval
import Shikaku.PatternWire

/-!
# What happens before a pattern policy decides?

For `01 20 24 00 91 FF` the [example](../../examples/frame.shk) binds
two views, an eight-bit count, and a four-bit kind. The caller supplies
only the original frame. We validate the [split descriptions](PatternWire.lean)
first and derive the contracts of the views. This lets the existing
[byte VM](ByteVM.lean) validate the decision, including its comparison
charges, before any input arrives.

At run time all budgets and input contracts precede recognition. The
[recognizer](PatternEval.lean) either supplies every binding or aborts
the entire call. Only a complete set of bindings reaches the decision.
-/

set_option autoImplicit false

namespace Shikaku.Pattern

/-- Any field or view referenced by the decision is either produced by
an earlier split or supplied by the host. The layout records the new
addresses. The body validator has checked all loads and the peak stack. -/
structure Validated where
  private mk ::
  contracts : List (UInt8 × Bytes.Contract)
  splits : List Split
  layout : Layout
  body : Bytes.Validated
  checked : check contracts splits = .ok layout
  fits : layout.steps + body.steps ≤ 1024

/-- The recognition prefix uses a separate bounded bank for bindings.
Every split and field adds one step, independent of the decision. -/
def Validated.steps (p : Validated) : Nat := p.layout.steps + p.body.steps
def Validated.reads (p : Validated) : Nat := p.layout.reads
def Validated.peak (p : Validated) : Nat := p.body.peak
def Validated.pairs (p : Validated) : UInt64 := p.body.pairs

/-- A captured integer occupies a word address in the decision, but
comes from the pattern. Exclude just those loads when recovering the
host's scalar table lengths. Local views have their own contracts. -/
def hostInputs (layout : Layout) (body : Bytes.Validated) : InputShape :=
  requiredInputs (body.ops.map fun leaf =>
    match leaf.resolve [] with
    | .word i => if layout.words.contains i then .lit 0 else .word i
    | op => op)

def Validated.inputs (p : Validated) : InputShape := hostInputs p.layout p.body

/-- Supply the decision validator with all and only the declared byte
slots and derived views. Each inferred contract uses the remaining
length bound, so equalities reserve pairs against the actual operand
types. The instruction bytes pass through unchanged. -/
def decisionBytes (hosts : List (UInt8 × Bytes.Contract)) (layout : Layout)
    (code : List UInt8) : List UInt8 :=
  let rows := (hosts ++ layout.views).mergeSort fun a b => a.1 <= b.1
  (Bytes.Program.mk rows []).encode ++ code

private def link (hosts : List (UInt8 × Bytes.Contract)) (splits : List Split)
    (code : List UInt8) : Option Validated :=
  if !Bytes.ordered hosts then none
  else
    match h : check hosts splits with
    | .error _ => none
    | .ok layout =>
      match Bytes.validate (decisionBytes hosts layout code) with
      | none => none
      | some body =>
        if ok : layout.steps + body.steps ≤ 1024 then
          some ⟨hosts, splits, layout, body, h, ok⟩
        else none

/-- A malformed header, invalid split, missing view, or ill-typed
decision rejects the program before it can inspect any host inputs. -/
def validate (bytes : List UInt8) : Option Validated :=
  if bytes.length > maxBytes then none
  else (decode bytes).bind fun (rows, splits, code) => link rows splits code

/-- Linking checks the host slots in their original order before
sorting them together with local views for the decision. Thus the
host table alone already has strictly increasing slot numbers. -/
theorem validate_ordered (bytes : List UInt8) (v : Validated)
    (valid : validate bytes = some v) : Bytes.ordered v.contracts = true := by
  unfold validate at valid
  split at valid
  · contradiction
  obtain ⟨⟨hosts, splits, code⟩, _, linked⟩ := Option.bind_eq_some_iff.mp valid
  simp only [link] at linked
  split at linked
  · contradiction
  next ordered =>
    split at linked
    · contradiction
    split at linked
    · contradiction
    split at linked
    · cases linked
      simpa using ordered
    · contradiction

/-- A successful assembly passes the same validation as untrusted
input. Check representability before encoding the field counts. -/
def assemble (p : Bytes.Program) (splits : List Split) : Except String (List UInt8) :=
  if !fitsWire p splits then .error "binary pattern count or width exceeds encoding limits"
  else
    let bytes := encode p splits
    if (validate bytes).isSome then .ok bytes
    else .error "invalid binary pattern program or resource limit exceeded"

/-- Assembly preserves every host contract and split, including literal
checks on unused fields. The validated decision is the original body
checked under the derived layout. In particular, the recognizer can
read those same patterns directly from the resulting bytecode. -/
theorem assemble_valid (p : Bytes.Program) (splits : List Split) (bytes : List UInt8)
    (built : assemble p splits = .ok bytes) :
    ∃ v, validate bytes = some v ∧ v.contracts = p.contracts ∧ v.splits = splits ∧
      Bytes.validate (decisionBytes p.contracts v.layout (p.code.flatMap Bytes.Instr.encode)) =
        some v.body := by
  -- The successful assembly branch gives both the file and the
  -- independent validator's acceptance of that file.
  unfold assemble at built
  split at built
  · contradiction
  rename_i fits
  simp at fits
  simp only at built
  split at built
  · rename_i valid
    cases built
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp valid
    refine ⟨v, hv, ?_⟩

    -- Roundtrip fixes the beginning of the decision stream exactly.
    -- Every successful link stores the result of validating that suffix.
    unfold validate at hv
    split at hv
    · contradiction
    rw [roundtrip p splits fits] at hv
    simp only [Option.bind_some] at hv
    unfold link at hv
    split at hv
    · contradiction
    split at hv
    · contradiction
    split at hv
    · contradiction
    next body accepted =>
      split at hv
      · cases hv
        exact ⟨rfl, rfl, accepted⟩
      · contradiction
  · contradiction

/-- A local overrides any host padding at its address. Only the 256
positions addressable by a byte matter. This list models lookup, not
the storage strategy of the Rust VM, which keeps the two banks apart. -/
def overlay {α : Type} (host : List α) (locals : List (UInt8 × α)) (blank : α) :
    List α :=
  (List.range 256).map fun i => (locals.lookup i.toUInt8).getD (host[i]?.getD blank)

/-- For every address, the installed value is the captured value if
one exists, and the unmodified host input otherwise. The default is
irrelevant at declared addresses because admission checks coverage. -/
theorem overlay_lookup {α : Type} (host : List α) (locals : List (UInt8 × α)) (blank : α)
    (i : UInt8) :
    (overlay host locals blank)[i.toNat]? =
      some ((locals.lookup i).getD (host[i.toNat]?.getD blank)) := by
  have bound : i.toNat < 256 := i.toNat_lt
  simp [overlay, bound]

/-- Install the bindings only for the duration of this invocation. -/
def Captures.facts (c : Captures) (f : FiniteFacts) : FiniteFacts :=
  { f with words := overlay f.words c.words 0 }

def Captures.table (c : Captures) (xs : Bytes.Table) : Bytes.Table :=
  overlay xs c.views []

/-- Eager recognition cannot be bypassed by negation, an unused
binding, or an inactive arm. The decision also checks the derived
contracts before using its validated pair reservations. -/
def Validated.evaluate (p : Validated) (f : FiniteFacts) (xs : Bytes.Table)
    (steps : Nat) (pairs : UInt64) (reads : Nat) : Except Bytes.Error Bool :=
  if steps < p.steps ∨ pairs < p.pairs ∨ reads < p.reads then .error .budgetExceeded
  else if !(f.covers p.inputs) || p.contracts.any (fun (i, _) => decide (xs.length ≤ i.toNat)) then
    .error .missingInput
  else if p.contracts.all (fun (i, c) => decide (c.accepts (xs[i.toNat]?.getD []).length)) then
    match recognize p.splits xs with
    | none => .error .recognition
    | some c => p.body.evaluate (c.facts f) (c.table xs) p.body.steps p.pairs
  else .error .lengthMismatch

/-- For every set of captures the decision terminates with the same
peak depth. This is a stack theorem independent of admission. -/
theorem Validated.terminates (p : Validated) (f : FiniteFacts) (xs : Bytes.Table)
    (c : Captures) :
    (Bytes.runLeaves (c.facts f).total (c.table xs) p.body.ops [] 0).map Prod.snd =
      some p.peak :=
  p.body.terminates _ _

/-- Describe all conditions for a decision without depending on which
Boolean it will be. The final checks are those of the ordinary byte VM
over the combined host and local inputs. -/
private theorem Validated.admission (p : Validated) (f : FiniteFacts) (xs : Bytes.Table)
    (steps : Nat) (pairs : UInt64) (reads : Nat) :
    (p.evaluate f xs steps pairs reads).isOk = true ↔
      p.steps ≤ steps ∧ p.pairs ≤ pairs ∧ p.reads ≤ reads ∧
      f.covers p.inputs = true ∧
      (∀ row ∈ p.contracts, row.1.toNat < xs.length) ∧
      (∀ row ∈ p.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length) ∧
      ∃ c, recognize p.splits xs = some c ∧
        (p.body.evaluate (c.facts f) (c.table xs) p.body.steps p.pairs).isOk = true := by
  -- Split on recognition, then convert each length test to a statement
  -- about every declared slot. A failed pattern makes either side false.
  cases h : recognize p.splits xs <;>
    simp only [evaluate, apply_ite Except.isOk, h] <;>
    simp [Except.isOk, Except.toBool, UInt64.not_lt, and_assoc]

/-- A decision exists exactly when all budgets, host inputs, and
patterns pass, and the captured inputs cover the validated decision.
These checks depend only on the inputs, never on its Boolean result. -/
theorem Validated.admission_iff (p : Validated) (f : FiniteFacts) (xs : Bytes.Table)
    (steps : Nat) (pairs : UInt64) (reads : Nat) :
    (p.evaluate f xs steps pairs reads).isOk = true ↔
      p.steps ≤ steps ∧ p.pairs ≤ pairs ∧ p.reads ≤ reads ∧
      f.covers p.inputs = true ∧
      (∀ row ∈ p.contracts, row.1.toNat < xs.length) ∧
      (∀ row ∈ p.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length) ∧
      ∃ c, recognize p.splits xs = some c ∧
        (c.facts f).covers p.body.inputs = true ∧
        (∀ row ∈ p.body.contracts, row.1.toNat < (c.table xs).length) ∧
        (∀ row ∈ p.body.contracts, row.2.accepts ((c.table xs)[row.1.toNat]?.getD []).length) := by
  -- The decision receives its exact validated budgets. Its two
  -- budget checks therefore hold by reflexivity.
  simp only [admission, Bytes.Validated.admission_iff, Validated.pairs, Nat.le_refl,
    UInt64.le_refl, true_and]
  rfl

/-- An assembly and a validation of those bytes preserve recognition
on every input. In particular, a mismatch in a helper has no decision
under negation or any other Boolean expression. -/
theorem assemble_recognition (p : Bytes.Program) (splits : List Split)
    (bytes : List UInt8) (built : assemble p splits = .ok bytes)
    (v : Validated) (valid : validate bytes = some v)
    (f : FiniteFacts) (xs : Bytes.Table) (steps : Nat) (pairs : UInt64) (reads : Nat)
    (ok : (v.evaluate f xs steps pairs reads).isOk = true) :
    ∃ c, recognize splits xs = some c ∧
      v.evaluate f xs steps pairs reads =
        v.body.evaluate (c.facts f) (c.table xs) v.body.steps v.pairs := by
  -- The validated program is unique. Replace its recognition prefix
  -- with the input to the assembler, including every destination.
  obtain ⟨v', hv, _, hs, _⟩ := assemble_valid p splits bytes built
  rw [valid, Option.some.injEq] at hv
  subst v'
  obtain ⟨_, _, _, _, _, _, c, hc, _⟩ := (v.admission f xs steps pairs reads).mp ok
  refine ⟨c, hs ▸ hc, ?_⟩

  -- The only branch returning a Boolean runs the checked decision
  -- with exactly these captures. The other branches contradict ok.
  unfold Validated.evaluate at ok ⊢
  rw [hc] at ok ⊢
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · rename_i budget coverage lengths
    rw [ite_eq_right budget, ite_eq_right coverage, ite_eq_left lengths]
  · contradiction

/-- Every decision, including a denial, fits all three caller budgets.
The instruction count includes every split, field, and original decision
instruction. Count pattern reads by their byte windows and equality work
by the actual pairs examined in the marker 02 decision semantics. -/
theorem Validated.accounting (p : Validated) (f : FiniteFacts) (xs : Bytes.Table)
    (steps : Nat) (pairs : UInt64) (reads : Nat)
    (ok : (p.evaluate f xs steps pairs reads).isOk = true) :
    (p.splits.map Split.steps).sum + (p.body.ops.map Bytes.Leaf.steps).sum = p.steps ∧
      p.steps ≤ 1024 ∧ p.steps ≤ steps ∧ (p.splits.map Split.reads).sum = p.reads ∧
      p.reads ≤ reads ∧ ∃ c n, recognize p.splits xs = some c ∧
      Bytes.pairWork p.body.contracts (c.table xs) p.body.ops = some n ∧
      n ≤ p.pairs.toNat ∧ p.pairs ≤ pairs := by
  -- Recognition costs include every split, irrespective of which
  -- clauses use its values. Only the augmented table can be used for
  -- the comparison proof, since a local may be shorter than its source.
  obtain ⟨budget, pairBudget, readBudget, _, _, _, c, bound, decision⟩ :=
    (p.admission f xs steps pairs reads).mp ok
  obtain ⟨recognitionSteps, recognitionReads⟩ := check_counts _ _ _ p.checked
  obtain ⟨bodySteps, n, work, limit⟩ :=
    p.body.accounting (c.facts f) (c.table xs) p.body.steps p.pairs decision
  exact ⟨by rw [bodySteps, ← recognitionSteps]; rfl, p.fits, budget,
    recognitionReads.symm, readBudget, c, n, bound, work, limit, pairBudget⟩

/-- Evaluate the original splits and a separately validated marker 02
decision. Derive steps and byte windows from the fields, independent
of the validator's cached totals. The caller supplies only the host
inputs. A failed recognition returns an error before any decision. -/
def reference (hosts : List (UInt8 × Bytes.Contract)) (splits : List Split)
    (layout : Layout) (body : Bytes.Validated) (f : FiniteFacts) (xs : Bytes.Table)
    (steps : Nat) (pairs : UInt64) (reads : Nat) : Except Bytes.Error Bool :=
  if (splits.map Split.steps).sum + body.steps ≤ steps ∧ body.pairs ≤ pairs ∧
      (splits.map Split.reads).sum ≤ reads then
    if f.covers (hostInputs layout body) ∧ (∀ row ∈ hosts, row.1.toNat < xs.length) then
      if ∀ row ∈ hosts, row.2.accepts (xs[row.1.toNat]?.getD []).length then
        match recognize splits xs with
        | none => .error .recognition
        | some c => body.evaluate (c.facts f) (c.table xs) body.steps body.pairs
      else .error .lengthMismatch
    else .error .missingInput
  else .error .budgetExceeded

/-- Assembly preserves every outcome, including host admission errors,
failed recognition, and both Boolean decisions. Validate the original
instructions with the derived view contracts, without reusing the
marker 03 decoder. A single validation works for every input. -/
theorem assemble_outcome (p : Bytes.Program) (splits : List Split) (bytes : List UInt8)
    (built : assemble p splits = .ok bytes) :
    ∃ v layout body, validate bytes = some v ∧ check p.contracts splits = .ok layout ∧
      Bytes.validate (Bytes.Program.mk ((p.contracts ++ layout.views).mergeSort
        (fun a b => a.1 <= b.1)) p.code).encode = some body ∧
      ∀ f xs steps pairs reads, v.evaluate f xs steps pairs reads =
        reference p.contracts splits layout body f xs steps pairs reads := by
  -- Reconstruct the ordinary byte program from the unmodified source
  -- code and the inferred contracts. Its encoding is exactly the
  -- decision stream with the augmented marker 02 header.
  obtain ⟨v, accepted, hosts, fields, decision⟩ := assemble_valid p splits bytes built
  refine ⟨v, v.layout, v.body, accepted, hosts ▸ fields ▸ v.checked, ?_, ?_⟩
  · simpa only [decisionBytes, Bytes.Program.encode, List.flatMap_nil, List.append_nil]
      using decision

  -- Static charges coincide with the sums of the split lengths and
  -- byte windows. The validator tests for a shortage, while the
  -- reference requires all budgets and all addresses to suffice.
  intro f xs steps pairs reads
  obtain ⟨stepEq, readEq⟩ := check_counts _ _ _ v.checked
  unfold Validated.evaluate reference
  rw [← ite_not]
  refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
  · simp [Validated.steps, Validated.pairs, Validated.reads, stepEq,
      readEq, fields, UInt64.not_lt]
  rw [← ite_not]
  refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
  · simp [Validated.inputs, hosts]
  refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
  · simp [hosts]
  simp [fields, Validated.pairs]

/-- After admission, a mismatch in the original split list is exactly
the recognition error of the assembled program. Earlier admission
errors take precedence, and no decision instruction can raise it. -/
theorem assemble_mismatch_iff (p : Bytes.Program) (splits : List Split)
    (bytes : List UInt8) (built : assemble p splits = .ok bytes)
    (v : Validated) (valid : validate bytes = some v)
    (f : FiniteFacts) (xs : Bytes.Table) (steps : Nat) (pairs : UInt64) (reads : Nat) :
    v.evaluate f xs steps pairs reads = .error .recognition ↔
      v.steps ≤ steps ∧ v.pairs ≤ pairs ∧ v.reads ≤ reads ∧
      f.covers v.inputs = true ∧
      (∀ row ∈ p.contracts, row.1.toNat < xs.length) ∧
      (∀ row ∈ p.contracts, row.2.accepts (xs[row.1.toNat]?.getD []).length) ∧
      recognize splits xs = none := by
  obtain ⟨v', hv, hosts, fields, _⟩ := assemble_valid p splits bytes built
  rw [valid, Option.some.injEq] at hv
  subst v'
  -- No path through the marker 02 interpreter can signal a failed
  -- split. That leaves only the recognition branch of the outer VM.
  have ordinary (c : Captures) :
      v.body.evaluate (c.facts f) (c.table xs) v.body.steps v.pairs ≠ .error .recognition := by
    unfold Bytes.Validated.evaluate
    split
    · simp
    split
    · simp
    split <;> simp
  have branch (d : Prop) [Decidable d] (x y : Except Bytes.Error Bool) :
      (if d then x else y) = .error .recognition ↔
        (d ∧ x = .error .recognition) ∨ (¬d ∧ y = .error .recognition) := by
    by_cases h : d <;> simp [h]
  cases h : recognize splits xs <;>
    simp only [Validated.evaluate, hosts, fields, h, branch] <;>
    simp [ordinary, UInt64.not_lt, and_assoc]

/-- Lookup after installing captured words is substitution over the
host's total facts. Padding in a temporary word slot has no effect. -/
theorem Captures.total (c : Captures) (f : FiniteFacts) :
    (c.facts f).total = { f.total with words := fun i =>
      match (c.words.lookup i) with
      | some v => v.toNat
      | none => f.total.words i } := by
  simp only [Captures.facts, FiniteFacts.total]
  congr 1
  funext i
  rw [overlay_lookup]
  cases c.words.lookup i <;> rfl

/-- Every Boolean returned by the assembled program is the answer
of the decision over the original captured fields. This includes
denials. The depth is the same for every successfully admitted input. -/
theorem assemble_decision (p : Bytes.Program) (splits : List Split)
    (bytes : List UInt8) (built : assemble p splits = .ok bytes)
    (v : Validated) (valid : validate bytes = some v)
    (f : FiniteFacts) (xs : Bytes.Table) (steps : Nat) (pairs : UInt64) (reads : Nat)
    (answer : Bool) (ok : v.evaluate f xs steps pairs reads = .ok answer) :
    ∃ c, recognize splits xs = some c ∧
      Bytes.runLeaves { f.total with words := fun i =>
        match (c.words.lookup i) with
        | some x => x.toNat
        | none => f.total.words i } (overlay xs c.views []) v.body.ops [] 0 =
          some (answer, v.peak) := by
  -- The same captures reach the body that would be obtained from
  -- the source splits. Replace their word table with direct lookup.
  obtain ⟨c, bound, body⟩ := assemble_recognition p splits bytes built v valid f xs
    steps pairs reads (by rw [ok]; rfl)
  refine ⟨c, bound, ?_⟩
  rw [← Captures.total]
  rw [body] at ok

  -- The body has a total run at the predicted depth. An admitted
  -- result fixes the other projection of that very same run.
  have depth := v.terminates f xs c
  unfold Bytes.Validated.evaluate at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · rename_i lengths
    simp only [Except.ok.injEq] at ok
    change Bytes.runLeaves (c.facts f).total (c.table xs) v.body.ops [] 0 = _
    cases run : Bytes.runLeaves (c.facts f).total (c.table xs) v.body.ops [] 0 with
    | none => simp [run] at depth
    | some result =>
      simp [run] at depth ok
      rw [← ok, ← depth]
  · contradiction

end Shikaku.Pattern
