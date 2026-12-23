import Shikaku.Surface.Selector

/-!
# Does the compiled caveat select the right restriction?

In [caveat.shk](../../examples/caveat.shk), a read satisfies ReadOnly
even at time 100. The same request fails ExpiresAt(100). Define each
decision without slots, then bind only the inputs the active arm needs.
The [selector theorem](Surface/Selector.lean) makes the other inputs
irrelevant, even though the VM evaluates both arms.

[Check.lean](../Check.lean) compares the named source with the literal
below. The [host test](../../rust/tests/caveat.rs) checks recognition
before supplying these inputs to Rust.
-/

set_option autoImplicit false

namespace Shikaku.CaveatExample

/-- One recognized restriction. A deadline is measured in the same
units as the request's current timestamp. -/
inductive Caveat where
  | readOnly
  | expiresAt (deadline : Nat)

/-- Specify the decision by case, independently of the slot layout. -/
def satisfied (read : Bool) (now : Nat) : Caveat → Bool
  | .readOnly => read
  | .expiresAt t => decide (now < t)

/-- Flag 0 selects ReadOnly. Its payload-free arm reads flag 1. The
other arm compares the current time in word 0 to the deadline in word 1. -/
def rule : Expr .flag :=
  Surface.select (.bit 0) (.flag 1) [.lt (.word 0) (.word 1)]

/-- Assign only the selector and the inputs needed by the active arm.
Everything else comes from an arbitrary complete table `pad`. -/
def bind (read : Bool) (now : Nat) (pad : Facts) : Caveat → Facts
  | .readOnly =>
    { pad with flags := fun i => if i == 0 then true else
        if i == 1 then read else pad.flags i }
  | .expiresAt t =>
    { pad with
      flags := fun i => if i == 0 then false else pad.flags i
      words := fun i => if i == 0 then now else
        if i == 1 then t else pad.words i }

/-- Pin the 24 bytes independently: header, three instructions for the
read arm, six for the deadline arm, and a final OR. -/
def bytes : List UInt8 := [
  0x53, 0x48, 0x4b, 1, 1, 0, 1, 1, 6, 0, 1, 0, 5, 0,
  2, 0, 2, 1, 10, 0, 6, 0, 7, 0
]

/-- The selector used by the frontend produces the pinned bytes. -/
theorem assembled : assemble rule = some bytes := by rfl

/-- With budget 10 the pinned bytecode implements the case distinction
for every caveat, request, and choice of padding. -/
theorem checked (read : Bool) (now : Nat) (pad : Facts) (c : Caveat) :
    execute (bind read now pad c) bytes 10 = some (satisfied read now c) := by
  -- Check the exact instruction stream and count. The compiler theorem
  -- then replaces VM execution by evaluation of the lowered expression.
  have cost : (compile rule).length = 10 := by rfl
  rw [bytecode_correct _ _ _ _ assembled (Nat.le_of_eq cost)]

  -- In each case the host flag points to a known position. Replace
  -- the full selector with that body. Only its active inputs remain.
  unfold rule
  cases c with
  | readOnly =>
    rw [Surface.select_correct _ _ _ _ (.flag 1) (by decide) (by rfl)]
    simp [Expr.eval, bind, satisfied]
  | expiresAt t =>
    rw [Surface.select_correct _ _ _ _ (.lt (.word 0) (.word 1)) (by decide) (by rfl)]
    simp [Expr.eval, bind, satisfied]

end Shikaku.CaveatExample
