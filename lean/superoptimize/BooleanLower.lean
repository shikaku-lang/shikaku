/-!
# Could any shorter program compute this truth table?

For example, bit 3 and bit 4 are the only ones set in `0x18`, the sign
test for addition overflow. The Rust table supplies a three-instruction
program. To show minimality we must rule out every shorter program,
even those the generator discarded on its way to that answer.

Check the lower bounds independently, using the logical registers
before instruction selection. One update costs one unit. The caller
observes all of X, must keep Z, and has no use for the final Y.
-/

set_option autoImplicit false

namespace Superoptimize.Boolean

/-- Each bit represents one input triple. Z is read-only, so a state
needs just the truth tables of the two writable registers X and Y. -/
abbrev State := UInt8 × UInt8

/-- In row `x + 2*y + 4*z`, x alternates every row, y every two rows,
and z every four. The eight bits for z therefore form `0xf0`. -/
def initial : State := (0xaa, 0xcc)

/-- In opcode `gate * 6 + destination * 3 + source`, both reads see the
old state, including when the source aliases the destination. The type
admits exactly the 18 choices for one instruction. -/
def step (regs : State) (i : Fin 18) : State :=
  let writeX := i.val % 6 < 3
  let dst := if writeX then regs.1 else regs.2
  let src := if i.val % 3 = 0 then regs.1 else if i.val % 3 = 1 then regs.2 else 0xf0
  let out := if i.val < 6 then dst &&& src else if i.val < 12 then dst ||| src else dst ^^^ src
  if writeX then (out, regs.2) else (regs.1, out)

/-- Execute instructions from left to right, starting with the three
input columns. Each bitwise operation acts on all eight rows at once. -/
def run (p : List (Fin 18)) : State := p.foldl step initial

/-! ## Why are eight bits enough? -/

/-- One row per input triple, using X as the least significant bit. -/
def index (x y z : Bool) : Nat := x.toNat + 2 * y.toNat + 4 * z.toNat

/-- Execute the opcode on an individual Boolean triple. Only the two
writable registers form the changing part of this machine too. -/
def rowStep (z : Bool) (regs : Bool × Bool) (i : Fin 18) : Bool × Bool :=
  let writeX := i.val % 6 < 3
  let dst := if writeX then regs.1 else regs.2
  let src := if i.val % 3 = 0 then regs.1 else if i.val % 3 = 1 then regs.2 else z
  let out := if i.val < 6 then dst && src else if i.val < 12 then dst || src else dst ^^ src
  if writeX then (out, regs.2) else (regs.1, out)

/-- Run on one input. The Z value is fixed for the entire program. -/
def runRow (p : List (Fin 18)) (x y z : Bool) : Bool × Bool :=
  p.foldl (rowStep z) (x, y)

/-- Unpack bit `k` of each register to recover the two scalar values. -/
private def row (k : Nat) (s : State) : Bool × Bool :=
  (s.1.toNat.testBit k, s.2.toNat.testBit k)

/-- Reading one row commutes with an update. Both registers matter,
since the next instruction may still read Y before overwriting it. -/
private theorem step_row (k : Nat) (s : State) (i : Fin 18) :
    row k (step s i) = rowStep ((0xf0 : UInt8).toNat.testBit k) (row k s) i := by
  -- Move the bit read through the destination and operand choices.
  -- Each operation on bytes computes the corresponding Boolean operation
  -- separately at every position. Split on which register changes.
  simp only [step, rowStep, row, apply_ite Prod.fst, apply_ite Prod.snd,
    apply_ite UInt8.toNat, apply_ite (fun a : Nat => a.testBit k),
    UInt8.toNat_and, UInt8.toNat_or, UInt8.toNat_xor,
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  split <;> simp_all

/-- Unpacking remains valid after any number of updates. -/
private theorem fold_row (k : Nat) (p : List (Fin 18)) (s : State) :
    row k (p.foldl step s) =
      p.foldl (rowStep ((0xf0 : UInt8).toNat.testBit k)) (row k s) := by
  -- Quantify over every starting state so the induction hypothesis
  -- applies to the registers left by the first instruction.
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => rw [List.foldl_cons, List.foldl_cons, ih, step_row]

/-- For every program and every input, its X output in the packed
truth table is the one obtained by executing on that input alone. -/
theorem run_row (p : List (Fin 18)) (x y z : Bool) :
    (run p).1.toNat.testBit (index x y z) = (runRow p x y z).1 := by
  -- Reduce just the eight possible initial rows. The program is still
  -- arbitrary, so this argument covers programs of any length.
  have h := congrArg Prod.fst (fold_row (index x y z) p initial)
  cases x <;> cases y <;> cases z <;> exact h

/-- A suffix can read both writable registers, so we need to know
that both bits stay clear on the all-zero input. -/
theorem zero_row (p : List (Fin 18)) :
    ((run p).1.toNat.testBit 0, (run p).2.toNat.testBit 0) = (false, false) := by
  -- No matter which operands are chosen, the first step leaves the
  -- two writable registers clear. The suffix starts in the same state.
  have zeros : ∀ l : List (Fin 18), runRow l false false false = (false, false) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h : rowStep false (false, false) i = (false, false) := by simp [rowStep]
      simpa only [runRow, List.foldl_cons, h] using ih

  exact (fold_row 0 p initial).trans (zeros p)

/-- Odd masks are impossible. Bit zero records the answer for three
zero inputs, and no available operation can make a one from zeros. -/
theorem preserves_zero (p : List (Fin 18)) : (run p).1.toNat % 2 = 0 := by
  have h := congrArg Prod.fst (zero_row p)
  simp [Nat.testBit_zero] at h
  omega

/-! ## Which outputs can short programs reach? -/

/-- To check a property `k` of every successor, unroll the 18 choices in
opcode order. Each pair of lines covers writes to X and then Y. Each
line reads X, Y, and Z in turn. Use natural numbers so the kernel can
reduce the bitwise operations directly even in the longest layer. -/
private def allNext (k : Nat → Nat → Bool) (x y : Nat) : Bool :=
  k (x &&& x) y && k (x &&& y) y && k (x &&& 0xf0) y &&
  k x (y &&& x) && k x (y &&& y) && k x (y &&& 0xf0) &&
  k (x ||| x) y && k (x ||| y) y && k (x ||| 0xf0) y &&
  k x (y ||| x) && k x (y ||| y) && k x (y ||| 0xf0) &&
  k (x ^^^ x) y && k (x ^^^ y) y && k (x ^^^ 0xf0) y &&
  k x (y ^^^ x) && k x (y ^^^ y) && k x (y ^^^ 0xf0)

/-- The unrolled check covers exactly the legal transitions from
these two input bytes. No instruction can be missing or miswired. -/
private theorem allNext_iff (k : Nat → Nat → Bool) (s : State) :
    allNext k s.1.toNat s.2.toNat = true ↔
      ∀ i, k (step s i).1.toNat (step s i).2.toNat = true := by
  -- Expand the finite quantifier in opcode order. The 18 operand pairs
  -- then match by reduction, including the self-aliasing cases.
  simp only [allNext, Bool.and_eq_true, and_assoc,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

/-- The last bitmap has just two gaps, at 0x68 / 2 and 0x9e / 2.
At every leaf use this test directly so the kernel can skip dispatch
on the depth. -/
private def lastLayer (x : Nat) : Bool :=
  Nat.testBit 0xffffffffffff7fffffefffffffffffff (x / 2)

/-- Proposed sets of reachable outputs at each depth, as bitmaps.
For each length n, start at `initial`, execute each length-n program
and set bit `x / 2` for its output x. Division by two loses nothing on
reachable outputs by `preserves_zero`. The sets need only be supersets
to establish lower bounds. Even an extra bit can only weaken the bound.

At depth zero the only possible output is the input X. The following
four layers have 8, 35, 101, and 126 outputs. Beyond that, allow every
output. The separate table check supplies concrete witnesses. -/
private def layer (n x : Nat) : Bool :=
  match n with
  | 0 => x == 0xaa
  | 1 => Nat.testBit 0x20800000002100100008200000000001 (x / 2)
  | 2 => Nat.testBit 0xb9e18050803108111069291408128021 (x / 2)
  | 3 => Nat.testBit 0xffe9f3fdf5fb6917976f7ff77ff7f7ff (x / 2)
  | 4 => lastLayer x
  | _ => true

/-- Return the first depth that permits this output mask. -/
def lower (x : UInt8) : Nat :=
  if layer 0 x.toNat then 0
  else if layer 1 x.toNat then 1
  else if layer 2 x.toNat then 2
  else if layer 3 x.toNat then 3
  else if layer 4 x.toNat then 4
  else 5

/-- If the search layer at depth n includes x, the first such
layer cannot occur later than n. -/
private theorem layer_bound (n : Nat) (x : UInt8) (h : layer n x.toNat = true) :
    lower x ≤ n := by
  -- At a depth below five the premise discharges one of the tests.
  -- From five onward even the final fallback satisfies the inequality.
  unfold lower
  match n with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [h, ite_true]
    repeat' split
    all_goals omega
  | n + 5 =>
    repeat' split
    all_goals omega

/-- Check the current X against its layer and recurse over every
legal next instruction. The first parameter counts slots remaining
out of four. Checking intermediate outputs covers early termination. -/
private def check : Nat → Nat → Nat → Bool
  | 0, x, _ => lastLayer x
  | n + 1, x, y => layer (4 - (n + 1)) x && allNext (check n) x y

set_option maxHeartbeats 4000000 in
/-- Kernel reduction checks all programs through length four, including
18^4 = 104,976 at length four. Five is the largest possible value of
`lower`, so longer programs require no search. -/
private theorem levelsChecked : check 4 0xaa 0xcc = true := by decide +kernel

/-- If a path consumes all but k slots of the checked tree, its
output belongs to the layer at depth 4 - k. -/
private theorem reaches (k : Nat) (s : State) (p : List (Fin 18))
    (h : check (p.length + k) s.1.toNat s.2.toNat = true) :
    layer (4 - k) (p.foldl step s).1.toNat = true := by
  -- Each instruction consumes one checked level. The spare slots k
  -- stay fixed, even when the path ends before the bottom layer.
  induction p generalizing s with
  | nil =>
    rw [List.length_nil, Nat.zero_add] at h
    cases k with
    | zero => exact h
    | succ k =>
      rw [check, Bool.and_eq_true] at h
      exact h.1
  | cons i p ih =>
    -- The root certifies all 18 successors, in particular the one
    -- used by this instruction. Follow it and apply the suffix bound.
    rw [List.length_cons, Nat.succ_add, check, Bool.and_eq_true] at h
    exact ih (step s i) ((allNext_iff _ s).mp h.2 i)

/-- Every program costs at least the proposed bound for its X result.
This quantifies over the entire grammar, independently of how the Rust
generator chooses representatives or breaks ties. -/
theorem lower_bound (p : List (Fin 18)) :
    lower (run p).1 ≤ p.length := by
  -- For a short program use its path in the checked tree. For a longer
  -- one its layer already allows every possible output.
  apply layer_bound
  by_cases h : p.length ≤ 4
  · have hp := reaches (4 - p.length) initial p (by
      rw [show p.length + (4 - p.length) = 4 by omega]
      exact levelsChecked)
    rw [show 4 - (4 - p.length) = p.length by omega] at hp
    exact hp
  · rw [show p.length = p.length - 5 + 5 by omega]
    rfl

end Superoptimize.Boolean
