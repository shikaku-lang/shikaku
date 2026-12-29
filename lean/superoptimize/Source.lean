import Probe
import Shikaku.ByteCorrect

/-!
# Does the source predicate accept these instructions?

A positive VM decision alone says nothing about which predicate
produced the program. Carry the checked entry and the two equations
linking it to the file and to the independently validated bytecode.
This lets us decide a statement about the source by running the VM.
-/

set_option autoImplicit false

namespace Superoptimize
open Shikaku

/-- Keep the source, bytecode, and instruction bytes distinct. The
first two belong to a compiled pattern. The third is its input. -/
structure CompiledPattern (source : String) where
  entry : Surface.Checked
  program : List UInt8
  vm : Pattern.Validated
  named : Parser.isNamed source = true
  checked : Surface.checkNamed source = .ok entry
  hosts : entry.contracts.isEmpty = false
  splits : entry.patterns.isEmpty = false
  built : compileProgram source = .ok program
  valid : Pattern.validate program = some vm
  covered : ({} : FiniteFacts).covers vm.inputs = true

/-- Compile through the ordinary driver. Recover the reference entry
once per file, before testing any instruction sequence. A probe has
no host-supplied scalar facts. All its fields come from the bytes. -/
def compilePattern (source : String) : Except String (CompiledPattern source) :=
  match built : compileProgram source with
  | .error msg => .error msg
  | .ok program =>
    match checked : Surface.checkNamed source, valid : Pattern.validate program with
    | .ok entry, some vm =>
      if h : Parser.isNamed source = true ∧ entry.contracts.isEmpty = false ∧
          entry.patterns.isEmpty = false ∧ ({} : FiniteFacts).covers vm.inputs = true then
        .ok ⟨entry, program, vm, h.1, checked, h.2.1, h.2.2.1, built, valid, h.2.2.2⟩
      else .error "expected a named binary pattern without scalar inputs"
    | _, _ => .error "expected a valid named binary pattern"

variable {source : String}

/-- The exact budgets suffice, and the empty scalar bank covers the
host inputs. The compiler theorem now gives the complete reference
outcome, even for a length error, a failed match, or a denial. -/
theorem CompiledPattern.agrees (p : CompiledPattern source) (bytes : List UInt8) :
    p.vm.evaluate {} [bytes] p.vm.steps p.vm.pairs p.vm.reads =
      p.entry.eval ({} : FiniteFacts).total [bytes] := by
  have preserves := compileProgram_named_bytes source p.entry p.program
    p.named p.checked p.hosts p.built
  simp only [PreservesBytes, p.splits, Bool.false_eq_true, ite_false] at preserves
  obtain ⟨v, valid, _, _, agrees⟩ := preserves
  rw [p.valid, Option.some.injEq] at valid
  subst v
  simpa [p.covered, UInt64.not_lt] using agrees {} [bytes] p.vm.steps p.vm.pairs p.vm.reads

/-- Require the source decision and the exact reviewed bytes. Their
value theorem applies to every incoming register file, even if the
pattern alone would admit another encoding. -/
def Probe.Certified (probe : Probe) (p : CompiledPattern source) (bytes : List UInt8) : Prop :=
  p.entry.eval ({} : FiniteFacts).total [bytes] = .ok true ∧ bytes = probe.code ∧
    ∀ r, probe.result bytes r = some (probe.expected r)

theorem Probe.certified_iff (probe : Probe) (p : CompiledPattern source) (bytes : List UInt8) :
    probe.accepts p.vm bytes = true ↔ probe.Certified p bytes := by
  constructor
  · intro ok
    obtain ⟨yes, result⟩ := probe.sound p.vm bytes ok
    refine ⟨(p.agrees bytes).symm.trans yes, ?_, result⟩
    simpa [accepts, yes] using ok
  · rintro ⟨yes, same, _⟩
    rw [accepts, p.agrees bytes, yes]
    simp [same]

/-- Decide the source and return-value claim with a single VM call and
an equality check. Proofs erase, so no register file is enumerated. -/
def Probe.certify (probe : Probe) (p : CompiledPattern source) (bytes : List UInt8) :
    Decidable (probe.Certified p bytes) :=
  decidable_of_iff (probe.accepts p.vm bytes = true) (probe.certified_iff p bytes)

end Superoptimize
