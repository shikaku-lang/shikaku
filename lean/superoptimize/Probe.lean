import Shikaku.PatternVM

/-!
# Which bytes does the return-value proof cover?

A change to a Shikaku pattern might admit another encoding. Require
both a positive VM decision and equality with the proved code. A new
implementation can join the list once it has a value theorem of its own.
-/

set_option autoImplicit false

namespace Superoptimize
open Shikaku

/-- An architecture supplies its incoming register file, a partial
interpreter, and the intended result for each initial state. Require
the proof when registering the probe, before reading any input file. -/
structure Probe where
  name : String
  code : List UInt8
  Regs : Type
  result : List UInt8 → Regs → Option Int
  expected : Regs → Int
  correct : ∀ r, result code r = some (expected r)

/-- Use the same complete byte sequence for recognition and execution.
Reject both a negative answer and any failure to evaluate. -/
def Probe.accepts (probe : Probe) (p : Pattern.Validated) (bytes : List UInt8) : Bool :=
  match p.evaluate {} [bytes] p.steps p.pairs p.reads with
  | .ok true => bytes == probe.code
  | _ => false

/-- Even if the pattern is too permissive, every successful check
implies the modeled result for all incoming register values. -/
theorem Probe.sound (probe : Probe) (p : Pattern.Validated) (bytes : List UInt8)
    (ok : probe.accepts p bytes = true) :
    p.evaluate {} [bytes] p.steps p.pairs p.reads = .ok true ∧
    ∀ r, probe.result bytes r = some (probe.expected r) := by
  unfold accepts at ok
  split at ok
  next h =>
    have same : bytes = probe.code := eq_of_beq ok
    exact ⟨h, same.symm ▸ probe.correct⟩
  next => contradiction

end Superoptimize
