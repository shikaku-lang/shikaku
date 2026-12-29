import Lean.Elab.Deriving.ToExpr
import Lean.Elab.Term
import Std.Tactic.BVDecide
import Shikaku.Preparation

/-!
# Can an external SAT solver justify a shorter comparison?

With a = 12 and b = 20, "not (a ≤ b)" and "b < a" both give false.
Swapping the loads and using < saves a negation. Does that work for
every pair?

[Our fork](../rust/shikaku-sat/) of SMT-Rex searches for a disagreement.
It supplies a list of clause derivations in LRAT format
when there is none. We try the full 64-bit circuit, then isolate the
one-bit step so the kernel can check a short certificate once for all
widths. The last theorem applies that proof to serialized VM programs.

See [the experiment](lrat/README.md) for reproduction and trust boundaries.
-/

set_option autoImplicit false

namespace Comparison

open Std.Sat Std.Tactic.BVDecide

/-- The original uses ≤, which we express as < or equality. Encoding it
directly as a negated, reversed < would assume the very rule under test.
XOR asks whether exactly one of the two expressions returns true. -/
def mismatch : BVLogicalExpr :=
  let a : BVExpr 64 := .var 0
  let b : BVExpr 64 := .var 1
  let le := BVLogicalExpr.gate .or (.literal (.bin a .ult b)) (.literal (.bin a .eq b))
  .gate .xor (.not le) (.literal (.bin b .ult a))

/-- Check a certificate against the formula reconstructed from the two
expressions. This implication also states what a successful replay means. -/
theorem wordOfCheck (cert : String) (ok : Reflect.verifyBVExpr mismatch cert = true)
    (a b : BitVec 64) : (!a.ule b) = b.ult a := by
  -- Specialize the bit-blaster's soundness theorem to slots 0 and 1.
  have h := Reflect.unsat_of_verifyBVExpr_eq_true mismatch cert ok
    (.branch 1 (.leaf ⟨a⟩) (.leaf ⟨b⟩))
  change ((! (a.ult b || (a == b))) ^^ b.ult a) = false at h

  -- The only encoding choice to justify is the split of ≤ into two cases.
  have le : a.ule b = (a.ult b || (a == b)) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, BitVec.ult_iff_lt,
      BitVec.ule_iff_le, ← BitVec.toNat_inj]
    exact Nat.le_iff_lt_or_eq
  rw [le]
  have agree : ∀ x y : Bool, (x ^^ y) = false → x = y := by decide
  exact agree _ _ h

/-! ## What does one more bit change?

Let x and y be the new high bits of a and b. If they differ, !x and y
agree and decide a ≤ b. Otherwise !x and y cancel each other out and
the answer p for the low bits decides. This is exactly majority(!x, y, p).
The same rule extends <.

Suppose the low bits already satisfy the rewrite. The reversed strict
comparison then starts with !p. A counterexample needs both extended
comparisons to give the *same* answer, since the first is negated.
We ask the SAT solver whether both can drive one shared output.
-/

/-- A literal pairs a zero-based variable number with the bit that satisfies it. -/
abbrev Lit := Nat × Bool

def neg (l : Lit) : Lit := (l.1, !l.2)
def holds (a : Nat → Bool) (l : Lit) := a l.1 == l.2
def majority (x y z : Bool) := (x && y) || (y && z) || (z && x)

/-- Two true inputs force a true output. Two false inputs force a
false output. Each implication takes one clause in conjunctive normal
form (CNF). Mixed inputs leave the output unconstrained. -/
def pair (x y out : Lit) (c : CNF Nat) : CNF Nat :=
  (c.add (.ofLiterals [neg x, neg y, out])).add (.ofLiterals [x, y, neg out])

/-- At least one of the three pairs agrees, so six clauses fix the output. -/
def gate (x y z out : Lit) (c : CNF Nat) : CNF Nat :=
  pair x y out (pair y z out (pair z x out c))

/-- Variables 0 and 1 are x and y, 2 is p, and 3 is the shared output. -/
def stepCNF : CNF Nat :=
  let lhs := gate (0, false) (1, true) (2, true) (3, true) .empty
  gate (1, false) (0, true) (2, false) (3, true) lhs

/-- Every assignment satisfies the enlarged formula exactly when the
new gate has the right value and the old clauses still hold. -/
theorem gate_eval (a : Nat → Bool) (x y z out : Lit) (c : CNF Nat) :
    CNF.eval a (gate x y z out c) =
    ((majority (holds a x) (holds a y) (holds a z) == holds a out) && CNF.eval a c) := by
  -- Read each clause as a disjunction and move polarity into its literals.
  have clause (i j k : Lit) : CNF.Clause.eval a (.ofLiterals [i, j, k]) =
      (holds a i || holds a j || holds a k) := by
    simp [CNF.Clause.eval, CNF.Clause.ofLiterals, holds, Bool.or_assoc]
  have flip (l : Lit) : holds a (neg l) = !holds a l := by
    unfold holds neg
    cases a l.1 <;> cases l.2 <;> rfl
  simp only [gate, pair, CNF.eval_add, clause, flip]

  -- Check just the truth table of one gate. This works even if the
  -- literals reuse a variable or the old formula already mentions it.
  generalize holds a x = X, holds a y = Y, holds a z = Z, holds a out = O,
    CNF.eval a c = C
  revert X Y Z O C
  decide

/-! ## Replay the two certificates -/

-- The full circuit is an executable regression test. No theorem takes
-- its result on trust. Below we prove the smaller check by reduction.
private def wordCertificate : String := by_elab
  return Lean.toExpr (← IO.FS.readFile "lrat/word64.lrat")

#guard Reflect.verifyBVExpr mismatch wordCertificate

-- Quote the parsed proof as data. Even an incorrect parser would still
-- have to supply a derivation accepted for the exact stepCNF above.
open Lean in
deriving instance ToExpr for LRAT.Action

def evidence : Array LRAT.IntAction := by_elab
  return Lean.toExpr (← LRAT.loadLRATProof "lrat/step.lrat")

-- Removing the final contradiction must make replay fail.
#guard !LRAT.check evidence.pop stepCNF

/-- The kernel checks the reduction of the standard LRAT checker to true.
Its soundness theorem then rules out every satisfying assignment. -/
theorem checked : stepCNF.Unsat :=
  LRAT.check_sound evidence stepCNF (by cbv)

/-! ## Can the checker and writer disagree about clause numbers?

The solver can derive y from x and (!x || y) before it sees !y.
Insert an unrelated (z || w) before !y. The checker numbers all
four inputs first. Clause 3 cannot supply y, since neither z nor w
is fixed. The first new clause is 5, and !y is 4.
An empty input clause also needs an explicit
final derivation, even though the solver can stop immediately.
-/

def units : CNF Nat :=
  let first := CNF.empty.add (.ofLiterals [(0, true)])
  let second := first.add (.ofLiterals [(0, false), (1, true)])
  let third := second.add (.ofLiterals [(2, true), (3, true)])
  third.add (.ofLiterals [(1, false)])

def emptyInput : CNF Nat := CNF.empty.add (.ofLiterals [])

def unitProof : Array LRAT.IntAction := by_elab
  return Lean.toExpr (← LRAT.loadLRATProof "lrat/units.lrat")

def emptyProof : Array LRAT.IntAction := by_elab
  return Lean.toExpr (← LRAT.loadLRATProof "lrat/empty.lrat")

theorem checkedUnits : units.Unsat :=
  LRAT.check_sound unitProof units (by cbv)

-- The old writer used the solver's internal numbers. Its last line
-- tries to propagate the unrelated third clause.
#guard !LRAT.check #[.addRup 3 #[2] #[1, 2], .addEmpty 6 #[3, 5]] units

theorem checkedEmpty : emptyInput.Unsat :=
  LRAT.check_sound emptyProof emptyInput (by cbv)

/-! ## From the certified step to arbitrary widths -/

/-- If the previous answers were complements, the next answers are too. -/
theorem next (x y p : Bool) : (!majority (!x) y p) = majority (!y) x (!p) := by
  -- Connect the shared output to the first gate. The certificate says
  -- the second gate must disagree with it on this very assignment.
  let assignment : Nat → Bool
    | 0 => x
    | 1 => y
    | 2 => p
    | _ => majority (!x) y p
  have h := checked assignment
  rw [stepCNF, gate_eval, gate_eval, CNF.eval_empty] at h
  simp [holds, assignment] at h
  exact (Bool.eq_not_of_ne h).symm

/-- Adding one high bit updates either unsigned comparison by majority. -/
theorem extend {w : Nat} (x y : Bool) (a b : BitVec w) :
    (BitVec.cons x a).ule (BitVec.cons y b) = majority (!x) y (a.ule b) ∧
    (BitVec.cons x a).ult (BitVec.cons y b) = majority (!x) y (a.ult b) := by
  -- Each new word is its high bit times 2^w plus a low part below
  -- 2^w. Equal offsets cancel. Unequal offsets dominate both low parts.
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, BitVec.toNat_cons', Nat.shiftLeft_eq]
  cases x <;> cases y <;> simp [majority] <;> omega

/-- Starting at width zero, preserve the complement at each new high bit. -/
theorem verified {w : Nat} (a b : BitVec w) : (!a.ule b) = b.ult a := by
  induction w with
  | zero => rw [BitVec.eq_nil a, BitVec.eq_nil b]; rfl
  | succ w ih =>
    -- Peel off the two high bits. Supply the induction hypothesis
    -- only for the low parts, then use the certified one-bit step.
    rw [← a.cons_msb_setWidth, ← b.cons_msb_setWidth,
      (extend _ _ _ _).1, (extend _ _ _ _).2, ← ih]
    exact next _ _ _

/-! ## Putting the comparison back in a program -/

open Shikaku

/-- The two instruction lists agree at any stack depth, with arbitrary
prefix p and continuation k. Both need the same input table lengths. -/
theorem reverseComparison
    (i j : UInt8) (f : FiniteFacts) (s : Stack) (p k : List Op) :
    let direct := Op.word i :: .word j :: .le :: .not :: k
    let shorter := Op.word j :: .word i :: .lt :: k
    run f.total (p ++ direct) s = run f.total (p ++ shorter) s ∧
    requiredInputs (p ++ direct) = requiredInputs (p ++ shorter) := by
  constructor
  · induction p generalizing s with
    | nil =>
      -- Both lists hand the flag to k. The VM reads each UInt64 as a
      -- natural number, exactly the conversion used by BitVec.ule and .ult.
      let word := fun (n : UInt8) => (f.words[n.toNat]?.getD 0).toBitVec
      exact congrArg (fun flag => run f.total k (.flag flag :: s))
        (verified (word i) (word j))
    -- An earlier step either fails on both sides or gives both the same stack.
    | cons op p ih => cases h : step f.total op s <;> simp [run, h, ih]

  -- Each load raises the required length to at least its index plus one.
  -- Taking the maximum in either order gives the same bound.
  · simp [requiredInputs, InputShape.record, Nat.max_comm, Nat.max_left_comm]

/-- Two loads, then a comparison, peak at the same depth in either order.
Negation leaves the height unchanged, so the direct form checks the same bound twice. -/
theorem reverseStack (i j : UInt8) (n : Nat) (p k : List Op) :
    fitsStack (p ++ (.word i :: .word j :: .le :: .not :: k)) n =
    fitsStack (p ++ (.word j :: .word i :: .lt :: k)) n := by
  induction p generalizing n with
  | nil => simp [fitsStack, ← Bool.and_assoc]
  | cons op p ih => simp [fitsStack, ih]

/-- Even short input tables give the same outcome. Require the original to fit
the format and caller instruction limits because only the replacement might fit. -/
theorem reverseFinite
    (i j : UInt8) (f : FiniteFacts) (p k : List Op) (budget : Nat) :
    let direct := p ++ (Op.word i :: .word j :: .le :: .not :: k)
    let shorter := p ++ (Op.word j :: .word i :: .lt :: k)
    direct.length ≤ 1024 → direct.length ≤ budget →
    executeFinite f (serialize direct) budget = executeFinite f (serialize shorter) budget := by
  intro direct shorter limit enough
  -- Saving an instruction preserves both upper bounds.
  have shorter_le : shorter.length ≤ direct.length := by
    simp [direct, shorter]

  -- Reduce finite execution to the input check and the VM on total facts.
  obtain ⟨result, inputs⟩ := reverseComparison i j f [] p k
  rw [executeFinite_eq f _ budget direct (roundtrip direct),
      executeFinite_eq f _ budget shorter (roundtrip shorter)]

  -- Decode both programs. The instruction checks pass, leaving equal stack
  -- bounds, required slots, and results on the same initial stack.
  simp [execute, roundtrip, fits, limit, enough, Nat.le_trans shorter_le limit,
    Nat.le_trans shorter_le enough]
  simp only [direct, shorter, result, inputs, reverseStack]

-- At budget three the replacement can run while the direct program
-- cannot. With enough budget, putting the loads in the wrong order
-- changes a denial into a permit on the example from the introduction.
private def sample : FiniteFacts := { words := [12, 20] }
private def directCode := serialize [.word 0, .word 1, .le, .not]
private def shorterCode := serialize [.word 1, .word 0, .lt]

#guard executeFinite sample directCode 3 == none
#guard executeFinite sample shorterCode 3 == some false
#guard executeFinite sample directCode 4 == some false
#guard executeFinite sample (serialize [.word 0, .word 1, .lt]) 4 == some true
#guard executeFinite { words := [12] } shorterCode 4 == none

-- Fail the check if a future change introduces a native evaluation axiom.
/-- info: 'Comparison.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked

/-- info: 'Comparison.reverseFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reverseFinite

end Comparison

/-- Write the two solver inputs to the build directory for offline regeneration. -/
def main : IO Unit := do
  let cnf := Std.Sat.AIG.toCNF Comparison.mismatch.bitblast.relabelNat
  IO.FS.writeFile ".lake/word64.cnf" cnf.dimacs
  IO.FS.writeFile ".lake/step.cnf" Comparison.stepCNF.dimacs
  IO.FS.writeFile ".lake/units.cnf" Comparison.units.dimacs
  IO.FS.writeFile ".lake/empty.cnf" Comparison.emptyInput.dimacs
