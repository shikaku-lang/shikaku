import Shikaku.Wire

/-!
# Which part of a lease survives compilation?

The [lease policy](../../examples/lease.shk) requires two resources of
one type, even though only the two timestamps affect its answer.
[Inference](Surface/Infer.lean) checks the type argument. Here we pin
the ten bytes and prove what the Lean VM does with them. [Check.lean](../Check.lean)
compares the actual source file with that literal.
-/

set_option autoImplicit false

namespace Shikaku.Lease

/-- A pair of host values can use any resource type R. A job ID and
a window ID may share a representation without sharing this type. -/
structure Value (R : Type) where
  resource : R
  «until» : Nat

/-- Two loads of opcode 2 followed by opcode 11 (unsigned <=).
The mandatory entry bindings id:3 and id:4 generate no loads. -/
def program : List UInt8 := [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 11, 0]

/-- Assembly of the erased comparison fixes both slot order and cost. -/
theorem assembled : assemble (.le (.word 0) (.word 1)) = some program := by rfl

/-- For every resource type, two leases with that type, and arbitrary
other facts, the VM returns exactly the comparison of their deadlines.
The host supplies both times in the same units. -/
theorem checked {R : Type} (x y : Value R) (f : Facts)
    (left : f.words 0 = x.until) (right : f.words 1 = y.until) :
    execute f program 3 = some (decide (x.until ≤ y.until)) := by
  -- Three instructions fit exactly. Once the compiler theorem gives
  -- the value of the comparison, replace just the two observed slots.
  rw [bytecode_correct _ _ _ _ assembled (by decide)]
  simp [Expr.eval, left, right]

end Shikaku.Lease
