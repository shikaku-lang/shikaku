import Lean.Elab.Deriving.ToExpr
import Lean.Elab.Term
import Std.Tactic.BVDecide
import Subtract

/-!
# How many binary gates does signed overflow need?

Let x and y be signed 32-bit words and z their wrapping sum. A circuit
gets their three sign bits for free. Each gate computes one Boolean
function of two bits. Wires can be reused, and a gate can even ignore
an argument. We count only gates computing the overflow bit. Extracting
and broadcasting bits, instruction selection, and timing are separate
questions.

The mask in `Saturation.addMask` uses two XORs and an AND. To rule out
every circuit with at most two gates, we reduce the possible values of
its intermediate wire to three SAT variables. Lean checks the solver's
LRAT refutation of the resulting six clauses.

The same lower bound applies to subtraction. Relabel the signs of
the operands and result using the identity (x + y) - y = x, which
also holds for wrapping arithmetic.
-/

set_option autoImplicit false

namespace Superoptimize.Overflow
open Std.Sat Std.Tactic.BVDecide
open Saturation

/-! ## Can one wire distinguish three cases? -/

/-- The two clauses exclude 00 and 11 respectively. SAT variables
start at zero here and at one in the solver's DIMACS input. -/
private def different (i j : Nat) (cnf : CNF Nat) : CNF Nat :=
  (cnf.add (.ofLiterals [(i, true), (j, true)])).add (.ofLiterals [(i, false), (j, false)])

/-- Each variable stands for the first gate's output on one row.
Every pair of rows needs different outputs. -/
def formula : CNF Nat :=
  different 0 1 (different 0 2 (different 1 2 .empty))

-- Quote the derivation, never the solver's verdict. Changing the parser
-- cannot make an incorrect proof pass the kernel's reduction below.
open Lean in
deriving instance ToExpr for LRAT.Action

private def evidence : Array LRAT.IntAction := by_elab
  return Lean.toExpr (← LRAT.loadLRATProof "overflow.lrat")

-- Removing the final contradiction leaves three derived units.
#guard !LRAT.check evidence.pop formula

theorem checked : formula.Unsat :=
  LRAT.check_sound evidence formula (by cbv)

/-- Read the clauses back as inequalities between actual wire values. -/
private theorem distinct (p q r : Bool) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False := by
  have inequality (a : Nat → Bool) (i j : Nat) (cnf : CNF Nat) :
      CNF.eval a (different i j cnf) = ((a i != a j) && CNF.eval a cnf) := by
    simp only [different, CNF.eval_add, CNF.Clause.eval, CNF.Clause.ofLiterals]
    cases hi : a i <;> cases hj : a j <;> simp [hi, hj]
  let assignment : Nat → Bool
    | 0 => p
    | 1 => q
    | _ => r
  have h := checked assignment
  rw [formula, inequality, inequality, inequality, CNF.eval_empty] at h
  simp [assignment, pq, pr, qr] at h

/-! ## Which inputs can actually occur? -/

inductive Input where
  | x | y | z
  deriving DecidableEq

abbrev Bits := Input → Bool
abbrev Gate := Bool → Bool → Bool

def signs (x y : Word) : Bits
  | .x => x.msb
  | .y => y.msb
  | .z => (x + y).msb

/-- The specification uses the exact integer sum and the signed
32-bit endpoints in `BitVec.saddOverflow`. -/
def Correct (c : Bits → Bool) : Prop :=
  ∀ x y : Word, c (signs x y) = x.saddOverflow y

/-- The two XORs compare the result with each operand. Overflow
requires both signs to have changed, so AND the comparisons. -/
def three (s : Bits) := (s .z ^^ s .x) && (s .z ^^ s .y)

theorem correct : Correct three := by
  intro x y
  rw [BitVec.saddOverflow_eq]
  simp only [three, signs]
  cases x.msb <;> cases y.msb <;> cases (x + y).msb <;> decide

-- Choose a concrete pair of signed operands for each sign triple.
-- The two equal-sign overflow cases use MAX + 1 and MIN + MIN.
private def sample : Bool → Bool → Bool → Word × Word
  | false, false, false => (0, 0)
  | false, false, true  => (BitVec.intMax 32, 1)
  | false, true,  false => (1, -1)
  | false, true,  true  => (0, -1)
  | true,  false, false => (-1, 1)
  | true,  false, true  => (-1, 0)
  | true,  true,  false => (BitVec.intMin 32, BitVec.intMin 32)
  | true,  true,  true  => (-1, -1)

/-- A counterexample on signs alone also rules out a candidate for
real additions. No unreachable row can strengthen our lower bound. -/
private theorem reachable (s : Bits) : ∃ x y, signs x y = s := by
  have table : ∀ a b c : Bool, let p := sample a b c
      let t := signs p.1 p.2
      t .x = a ∧ t .y = b ∧ t .z = c := by decide
  let p := sample (s .x) (s .y) (s .z)
  obtain ⟨hx, hy, hz⟩ := table (s .x) (s .y) (s .z)
  refine ⟨p.1, p.2, ?_⟩
  funext i
  cases i
  · exact hx
  · exact hy
  · exact hz

/-! ## What can the first gate tell the second?

The first gate misses at least one input k. Hold its two other inputs
fixed and vary k. A correct second gate must produce the pair of answers
for that row from just the intermediate bit and the varying bit.

It is convenient to tabulate (x, y, !z), since overflow means all three
are equal. This just orders the rows and columns of the truth table.
The gates still receive the original signs. With k indexing the column,
the rows 00, 01, 11 require pairs 10, 00, 01 respectively. Thus no two
of these rows can share an intermediate bit.
-/

private def row (k : Input) (u v t : Bool) : Bits :=
  match k with
  | .x => fun | .x => t | .y => u | .z => !v
  | .y => fun | .x => u | .y => t | .z => !v
  | .z => fun | .x => u | .y => v | .z => !t

-- Varying the column leaves both inputs of the first gate alone.
private theorem fixed (k i : Input) (h : i ≠ k) (u v t : Bool) :
    row k u v t i = row k u v false i := by
  cases k <;> cases i <;> first | rfl | exact absurd rfl h

/-- A cascade has one intermediate bit plus a direct input to the
second gate. The first gate may read the same input twice. -/
private theorem cascade (a b d : Input) (f g : Gate) :
    ¬Correct (fun s => g (f (s a) (s b)) (s d)) := by
  intro ok
  have unused : ∃ k : Input, a ≠ k ∧ b ≠ k := by
    cases a <;> cases b <;>
      first | exact ⟨.x, by decide⟩ | exact ⟨.y, by decide⟩ | exact ⟨.z, by decide⟩
  obtain ⟨k, ha, hb⟩ := unused
  let code := fun u v => f (row k u v false a) (row k u v false b)
  have table (u v t : Bool) :
      g (code u v) (row k u v t d) = ((u == v) && (u == t)) := by
    have result : three (row k u v t) = ((u == v) && (u == t)) := by
      revert u v t
      cases k <;> decide
    obtain ⟨x, y, eq⟩ := reachable (row k u v t)
    unfold code
    rw [← fixed k a ha u v t, ← fixed k b hb u v t, ← result, ← eq, correct]
    exact ok x y

  -- If the direct input also misses k, changing just the column of
  -- the first row cannot change the answer. But 10 requires a change.
  have direct : d = k := by
    by_cases h : d = k
    · exact h
    have bad := table false false true
    rw [fixed k d h, table] at bad
    contradiction
  subst d
  have column (u v t : Bool) : row k u v t k = row k false false t k := by
    cases k <;> rfl

  -- Different required answers in a single column force different
  -- codes. Column 0 separates 00 from both other rows, and column 1
  -- separates 01 from 11. These are exactly the three SAT constraints.
  have separate (u v w z t : Bool)
      (h : ((u == v) && (u == t)) ≠ ((w == z) && (w == t))) :
      code u v ≠ code w z := by
    intro eq
    apply h
    rw [← table u v t, ← table w z t, eq, column u v t, column w z t]
  exact distinct (code false false) (code false true) (code true true)
    (separate _ _ _ _ false (by decide)) (separate _ _ _ _ false (by decide))
    (separate _ _ _ _ true (by decide))

/-! ## Count gates, including shared intermediates -/

/-- A circuit starts with wires indexed by ι and adds n binary gates.
After each gate, `none` is the new wire and `some i` names the old wire i.
Both inputs of a gate can name any earlier wire, including the same one.
A return can read any available wire for free. -/
inductive Circuit : Type → Nat → Type 1 where
  | read {ι : Type} (i : ι) : Circuit ι 0
  | gate {ι : Type} {n : Nat} (f : Gate) (a b : ι) (next : Circuit (Option ι) n) :
      Circuit ι (n + 1)

def Circuit.eval {ι : Type} {n : Nat} : Circuit ι n → (ι → Bool) → Bool
  | .read i, s => s i
  | .gate f a b next, s => next.eval fun
    | none => f (s a) (s b)
    | some i => s i

/-- Reuse the sum's sign for both XORs, then AND the two newest wires. -/
def program : Circuit Input 3 :=
  .gate Bool.xor .z .x <|
  .gate Bool.xor (some .z) (some .y) <|
  .gate Bool.and (some none) none (.read none)

/-- The mask used by both saturation corrections broadcasts this
circuit's answer into every bit of the word. At index zero the shift
reads bit 31. Every higher index gets a copy of that same sign bit. -/
theorem mask (x y : Word) : addMask x y (x + y) =
    if program.eval (signs x y) then BitVec.allOnes 32 else 0#32 := by
  have broadcast (v : Word) (i : Nat) (hi : i < 32) : (v.sshiftRight 31)[i] = v.msb := by
    rw [BitVec.getElem_sshiftRight]
    split
    · have : i = 0 := by omega
      subst i
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by decide)]
    · rfl
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [addMask, broadcast, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  change program.eval (signs x y) = _
  cases program.eval (signs x y)
  · exact (BitVec.getElem_zero hi).symm
  · exact (BitVec.getElem_allOnes i hi).symm

/-- The three-gate implementation is correct and no smaller circuit
works for every addition, even if each gate can choose an arbitrary
binary Boolean function. -/
theorem minimal :
    Correct program.eval ∧ ∀ {n} (c : Circuit Input n), Correct c.eval → 3 ≤ n := by
  refine ⟨correct, ?_⟩
  intro n c ok

  -- A projection or a single binary gate would give a cascade whose
  -- last gate ignores the direct input. Both are therefore impossible.
  have one (a b : Input) (f : Gate) : ¬Correct (fun s => f (s a) (s b)) :=
    cascade a b a f (fun p _ => p)
  have wire (a : Input) : ¬Correct (fun s => s a) := one a a (fun p _ => p)
  cases c with
  | read i => exact False.elim (wire i ok)
  | gate f a b next =>
    cases next with
    | read i =>
      cases i with
      | none => exact False.elim (one a b f ok)
      | some i => exact False.elim (wire i ok)
    | gate g l r next =>
      cases next with
      | gate _ _ _ _ => omega
      | read out =>
        exfalso
        -- Return an earlier wire, or inspect the inputs of the last
        -- gate. Reading the intermediate twice is another unary use.
        match out with
        | some (some i) => exact wire i ok
        | some none => exact one a b f ok
        | none =>
          match l, r with
          | some i, some j => exact one i j g ok
          | none, some j => exact cascade a b j f g ok
          | some i, none => exact cascade a b i f (fun p q => g q p) ok
          | none, none => exact cascade a b a f (fun p _ => g p p) ok

/-! ## Does subtraction need the same number of gates?

Write z for the wrapping sum x + y. The wrapping difference z - y
then gives x, even when the addition overflowed. So the input and
result signs simply exchange places. Relabeling the wires costs no
gates and lets both directions share the same checked refutation.
-/

/-- Rename only the input wires. At each gate, preserve the new
wire named by `none` and carry the renaming through `some`. -/
private def Circuit.relabel {ι κ : Type} {n : Nat} (c : Circuit ι n) (f : ι → κ) : Circuit κ n :=
  match c with
  | .read i => .read (f i)
  | .gate g a b next => .gate g (f a) (f b) (next.relabel (Option.map f))

/-- Reading renamed wires is equivalent to supplying renamed inputs.
The first gate sees the same bits, so the induction hypothesis applies
to the remaining gates with the same new intermediate bit. -/
private theorem Circuit.eval_relabel {ι κ : Type} {n : Nat} (c : Circuit ι n)
    (f : ι → κ) (s : κ → Bool) : (c.relabel f).eval s = c.eval (s ∘ f) := by
  induction c generalizing κ with
  | read => rfl
  | gate g a b next ih =>
    simp only [relabel, eval]
    rw [ih]
    congr 1
    funext i
    cases i <;> rfl

private def swapXZ : Input → Input
  | .x => .z
  | .y => .y
  | .z => .x

def subSigns (x y : Word) : Bits
  | .x => x.msb
  | .y => y.msb
  | .z => (x - y).msb

/-- The two XORs now compare the minuend with the difference and
the subtrahend. The AND requires both comparisons to find a mismatch. -/
def subProgram : Circuit Input 3 := program.relabel swapXZ

/-- Enumerating the sign triples equates this circuit with signed
subtraction overflow, including the cases where the result is zero. -/
theorem sub_correct (x y : Word) : subProgram.eval (subSigns x y) = x.ssubOverflow y := by
  change ((x.msb ^^ (x - y).msb) && (x.msb ^^ y.msb)) = _
  rw [BitVec.ssubOverflow_eq]
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> decide

/-- Broadcasting this bit gives the mask used in the Rust subtraction. -/
theorem sub_mask (x y : Word) : subMask x y (x - y) =
    if subProgram.eval (subSigns x y) then BitVec.allOnes 32 else 0#32 := by
  rw [sub_correct, sub_flag]

/-- Any cheaper detector for signed subtraction would give one for
signed addition with exactly the same gates and shared intermediates. -/
theorem sub_minimal :
    (∀ x y, subProgram.eval (subSigns x y) = x.ssubOverflow y) ∧
    ∀ {n} (c : Circuit Input n), (∀ x y, c.eval (subSigns x y) = x.ssubOverflow y) → 3 ≤ n := by
  refine ⟨sub_correct, ?_⟩
  intro n c ok
  apply minimal.2 (c.relabel swapXZ)
  intro x y

  -- All three signs in the renamed inputs come from the real
  -- subtraction (x + y) - y, with both operations modulo 2^32.
  have same : signs x y ∘ swapXZ = subSigns (x + y) y := by
    funext i
    cases i with
    | x | y => rfl
    | z =>
      change x.msb = (x + y - y).msb
      rw [BitVec.add_sub_cancel]

  -- Use the proposed detector on these operands. Unwinding the
  -- three-gate program swaps the signs back to their original order.
  rw [Circuit.eval_relabel, same, ok, ← sub_correct, ← same]
  exact correct x y

-- Keep certificate replay inside the kernel, even after refactoring.
/-- info: 'Superoptimize.Overflow.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimal

/-- info: 'Superoptimize.Overflow.sub_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sub_minimal

end Superoptimize.Overflow

/-- Export the same formula for offline proof regeneration. -/
def main : IO Unit :=
  IO.FS.writeFile ".lake/overflow.cnf" Superoptimize.Overflow.formula.dimacs
