import Overflow
import Std.Sat.CNF.Dimacs

/-!
# Can a six-byte logical window detect signed overflow?

The prefix leaves the wrapping result in r2. The suffix overwrites r1
and broadcasts bit 31 of r0. A window may write r0 and r1, but must
preserve r2. Observe the return value in r0 only. The modeled register
operations exclude flags, timing, interrupts, and the behavior of RTS.

The kernel proofs use Shikaku's existing arithmetic and circuit bounds.
They need no assumptions about the SAT encoder or the search procedure.
The executable checks below tie the two witnesses to the assembled bytes.
-/

set_option autoImplicit false
open Superoptimize Superoptimize.Overflow Superoptimize.Saturation

namespace Window

inductive Op where
  | band | bor | bxor

structure Inst where
  op : Op
  dst1 : Bool
  src : Input

-- Use x, y, and z to name r0, r1 and r2 throughout the window. Only
-- the first two can be overwritten. Both reads precede the write.
def dst (i : Inst) : Input := if i.dst1 then .y else .x

def word : Op → Word → Word → Word
  | .band => (· &&& ·)
  | .bor => (· ||| ·)
  | .bxor => (· ^^^ ·)

def bit : Op → Gate
  | .band => Bool.and
  | .bor => Bool.or
  | .bxor => Bool.xor

def run {α : Type} (op : Op → α → α → α) : List Inst → (Input → α) → α
  | [], r => r .x
  | i :: rest, r =>
    let value := op i.op (r (dst i)) (r i.src)
    run op rest (fun j => if j = dst i then value else r j)

def seed (x y z : Word) : Input → Word
  | .x => x
  | .y => y
  | .z => z

-- One bit evolves independently. In particular, an arbitrary low
-- word cannot affect the sign bit read by the suffix.
theorem top (p : List Inst) (r : Input → Word) :
    (run word p r).msb = run bit p (fun j => (r j).msb) := by
  induction p generalizing r with
  | nil => rfl
  | cons i rest ih =>
    simp only [run]
    rw [ih]
    congr 1
    funext j
    by_cases h : j = dst i
    · cases i.op <;> simp [h, word, bit]
    · simp [h]

-- Translate a destructive update into a fresh circuit wire. The
-- destination names the new wire (none). Other registers still refer
-- to the old wires (some). Even self-aliasing costs exactly one gate.
def net {ι : Type} (p : List Inst) (w : Input → ι) : Circuit ι p.length :=
  match p with
  | [] => .read (w .x)
  | i :: rest => .gate (bit i.op) (w (dst i)) (w i.src)
      (net rest (fun j => if j = dst i then none else some (w j)))

theorem wires {ι : Type} (p : List Inst) (w : Input → ι) (s : ι → Bool) :
    (net p w).eval s = run bit p (fun j => s (w j)) := by
  induction p generalizing ι with
  | nil => rfl
  | cons i rest ih =>
    simp only [net, Circuit.eval, run]
    rw [ih]
    congr 1
    funext j
    by_cases h : j = dst i <;> simp [h]

-- The upstream theorems allow any binary gate and unrestricted sharing.
-- Thus their lower bounds also apply with our destructive operands.
theorem add_bound (p : List Inst) (ok : ∀ x y : Word,
    (run word p (seed x y (x + y))).msb = x.saddOverflow y) : 3 ≤ p.length := by
  apply minimal.2 (net p id)
  intro x y
  rw [wires, ← ok, top]
  congr 1
  funext j
  cases j <;> rfl

theorem sub_bound (p : List Inst) (ok : ∀ x y : Word,
    (run word p (seed x y (x - y))).msb = x.ssubOverflow y) : 3 ≤ p.length := by
  apply sub_minimal.2 (net p id)
  intro x y
  rw [wires, ← ok, top]
  congr 1
  funext j
  cases j <;> rfl

-- Pin the recovered witnesses in issue order. The addition XORs
-- commute. Subtraction must read x before clobbering r0.
def add : List Inst :=
  [⟨.bxor, false, .z⟩, ⟨.bxor, true, .z⟩, ⟨.band, false, .y⟩]

def sub : List Inst :=
  [⟨.bxor, true, .x⟩, ⟨.bxor, false, .z⟩, ⟨.band, false, .y⟩]

-- Address the same overflow predicates as the lower bounds above.
theorem add_bit (x y : Word) :
    (run word add (seed x y (x + y))).msb = x.saddOverflow y := by
  change ((x ^^^ (x + y)) &&& (y ^^^ (x + y))).msb = _
  rw [BitVec.xor_comm x (x + y), BitVec.xor_comm y (x + y),
      BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  exact Overflow.correct x y

theorem sub_bit (x y : Word) :
    (run word sub (seed x y (x - y))).msb = x.ssubOverflow y := by
  change ((x ^^^ (x - y)) &&& (y ^^^ x)).msb = _
  rw [BitVec.xor_comm y x, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  exact sub_correct x y

-- Replicate the wrapped sign, then flip bit 31 to select the endpoint.
-- XOR with z gives the correction. Broadcast the overflow bit and keep
-- only the correction bits enabled by that mask.
def finish (r0 r2 : Word) : Word :=
  let r1 := r2.sshiftRight 31
  let r1 := r1 ^^^ r2
  let r1 := r1 ^^^ BitVec.intMin 32
  let r0 := r0.sshiftRight 31
  let r0 := r0 &&& r1
  r0 ^^^ r2

theorem sum (x y : Word) :
    (finish (run word add (seed x y (y + x))) (y + x)).toInt =
      clamp (x.toInt + y.toInt) := by
  rw [BitVec.add_comm y x]
  change (finish ((x ^^^ (x + y)) &&& (y ^^^ (x + y))) (x + y)).toInt = _
  unfold finish
  dsimp only
  rw [BitVec.xor_comm x (x + y), BitVec.xor_comm y (x + y),
      BitVec.xor_comm ((x + y).sshiftRight 31), BitVec.xor_comm _ (x + y)]
  exact add_xor x y

theorem difference (x y : Word) :
    (finish (run word sub (seed x y (x - y))) (x - y)).toInt =
      clamp (x.toInt - y.toInt) := by
  change (finish ((x ^^^ (x - y)) &&& (y ^^^ x)) (x - y)).toInt = _
  unfold finish
  dsimp only
  rw [BitVec.xor_comm y x, BitVec.xor_comm ((x - y).sshiftRight 31),
      BitVec.xor_comm _ (x - y)]
  exact sub_xor x y

end Window

#print axioms Window.sum
#print axioms Window.difference
#print axioms Window.add_bit
#print axioms Window.sub_bit
#print axioms Window.add_bound
#print axioms Window.sub_bound

namespace Replay
open Std.Sat Std.Tactic.BVDecide

-- Each form has high byte 0x19. The two low register fields select
-- src and dst, with the operation in bits 7 and 3. Compare against
-- pi32v2-llvm's assembly output, including the fixed prefix and suffix.
def encode (i : Window.Inst) : List UInt8 :=
  let base : UInt8 := match i.op with
    | .band => 0x80
    | .bor => 0x00
    | .bxor => 0x08
  let src : UInt8 := match i.src with
    | .x => 0
    | .y => 1
    | .z => 2
  [base + 16 * src + (if i.dst1 then 1 else 0), 0x19]

/-- Count actual encoded bytes. Only the compact register forms in
this grammar have a uniform two-byte cost. A three-register XOR on
pi32v2 can take four bytes even though it still counts as one gate. -/
theorem encoded_length (p : List Window.Inst) :
    (p.flatMap encode).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have two : (encode i).length = 2 := rfl
    omega

/-- The two witnesses attain the minimum byte count among all windows
computing the same overflow bit with these registers and operations.
The surrounding wrapping operation and correction stay fixed. -/
theorem add_minimum_bytes (p : List Window.Inst) (ok : ∀ x y : Word,
    (Window.run Window.word p (Window.seed x y (x + y))).msb = x.saddOverflow y) :
    (Window.add.flatMap encode).length ≤ (p.flatMap encode).length := by
  rw [encoded_length, encoded_length]
  exact Nat.mul_le_mul_left 2 (Window.add_bound p ok)

theorem sub_minimum_bytes (p : List Window.Inst) (ok : ∀ x y : Word,
    (Window.run Window.word p (Window.seed x y (x - y))).msb = x.ssubOverflow y) :
    (Window.sub.flatMap encode).length ≤ (p.flatMap encode).length := by
  rw [encoded_length, encoded_length]
  exact Nat.mul_le_mul_left 2 (Window.sub_bound p ok)

def image (sub : Bool) : List UInt8 :=
  let start : List UInt8 := if sub then [0x0a, 0x1e] else [0x12, 0x1c]
  let window := if sub then Window.sub else Window.add
  start ++ window.flatMap encode ++
    [0xa9,0xbf, 0x29,0x19, 0x39,0x3f, 0x88,0xbf, 0x90,0x19, 0x28,0x19, 0x80,0x00]

-- Independently reconstruct the ordered CNF. Each of the n positions
-- has 18 choices. Each row then has three initial variables and two
-- fresh writable registers per position. Lean uses zero-based names.
abbrev Lit := Nat × Bool

def problem (sub : Bool) (n : Nat) : CNF Nat := Id.run do
  let mut f : CNF Nat := .empty
  for t in [:n] do
    let offset := 18 * t
    f := f.add (.ofLiterals ((List.range 18).map fun j => (offset + j, true)))
    for j in [:18] do
      for k in [:j] do
        f := f.add (.ofLiterals [(offset + j, false), (offset + k, false)])
  for row in [:8] do
    let start := 18 * n + row * (3 + 2 * n)
    for r in [:3] do
      f := f.add (.ofLiterals [(start + r, row.testBit r)])
    -- After t steps, r2 still names its original wire. The other two
    -- wires are either the inputs or the last pair allocated.
    let reg := fun (t r : Nat) =>
      if r == 2 || t == 0 then start + r else start + 1 + 2 * t + r
    for t in [:n] do
      for j in [:18] do
        let skip : Lit := (18 * t + j, false)
        let d := (j / 3) % 2
        let s := j % 3
        for a in [false, true] do
          for b in [false, true] do
            let v := match j / 6 with
              | 0 => a && b
              | 1 => a || b
              | _ => a ^^ b
            f := f.add (.ofLiterals [skip, (reg t d, !a), (reg t s, !b), (reg (t+1) d, v)])
        for b in [true, false] do
          f := f.add (.ofLiterals [skip, (reg t (1-d), !b), (reg (t+1) (1-d), b)])
    let goal := if sub then row == 1 || row == 6 else row == 3 || row == 4
    f := f.add (.ofLiterals [(reg n 0, goal)])
  return f

end Replay

/-- The circuit theorem uses the kernel-checked proof in overflow.lrat.
Compare both the six clauses and the exact derivation with this run.
The length-three instances have a witness instead of a refutation. -/
def Replay.checkFiles (dir : String) : IO Unit := do
  unless (← IO.FS.readFile s!"{dir}/overflow.cnf") == Overflow.formula.dimacs do
    throw (IO.userError "circuit clauses differ from the proved formula")
  unless (← IO.FS.readFile s!"{dir}/overflow.lrat") == (← IO.FS.readFile "overflow.lrat") do
    throw (IO.userError "circuit proof differs from the kernel-checked refutation")
  for sub in [false, true] do
    let name := if sub then "subtract" else "add"
    let bytes ← IO.FS.readBinFile s!"{dir}/{name}.bin"
    unless bytes.toList == Replay.image sub do
      throw (IO.userError s!"{name} bytes differ from the checked witness")
    IO.println s!"{name} matches all {bytes.size} bytes"
    for n in [:4] do
      let path := s!"{dir}/{name}-{n}"
      let f := Replay.problem sub n
      unless (← IO.FS.readFile (path ++ ".cnf")) == f.dimacs do
        throw (IO.userError s!"unexpected clauses at {path}")
      if n < 3 then
        let proof ← Std.Tactic.BVDecide.LRAT.loadLRATProof (path ++ ".lrat")
        unless Std.Tactic.BVDecide.LRAT.check proof f do
          throw (IO.userError s!"failed LRAT replay at {path}")
        if Std.Tactic.BVDecide.LRAT.check proof.pop f then
          throw (IO.userError s!"truncated refutation accepted at {path}")
        IO.println s!"{name} length {n} checked {proof.size} LRAT steps"
