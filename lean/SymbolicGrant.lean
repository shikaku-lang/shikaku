import Lean.Elab.Tactic.BVDecide
import Lean.Meta.Tactic.BVDecide
import CheckSynthesis

/-!
# What if the instruction bytes themselves are symbolic?

A pass at tick 39 alone could be explained by a constant. Ask for a
single program that explains all six observations in [CheckSynthesis](CheckSynthesis.lean).
Keep the four-byte header fixed and let a SAT solver choose the 64 bits
of the body, including every opcode and operand.

Like the WebSynth example in [Torlak and Bodik, section 4.1][rosette],
we give the interpreter concrete data and leave the program unknown.
Here we build the formula explicitly. The interpreter supplies the
meaning of each step. The solver only proposes bytes. Lean checks them
against the independently derived result before we write the file.

[rosette]: https://homes.cs.washington.edu/~bodik/ucb/Files/2013/onward13.pdf
-/

set_option autoImplicit false

namespace SymbolicGrant

open Lean Meta Tactic BVDecide
open Lean.Elab
open Synthesis

/-- Try every current short opcode with operands 0 through 2. Only
the word table is available. This includes small literals, Boolean
operations, and comparisons, in any position. This alphabet bounds
discovery only. The uniqueness proof covers arbitrary scalar bytes. -/
private def choices : List Shikaku.Op :=
  (List.range 16).flatMap fun op => ([0, 1, 2] : List UInt8).filterMap fun arg =>
    match Shikaku.Op.decode op.toUInt8 arg with
    | some (.flag _) | some (.ident _) => none
    | result => result

#guard choices.length == 21

/-- Build a proposition over the shared bit vector `code`. From stack s
and a given number of instructions left, which suffixes finish with the
specified decision on facts f? A branch is guarded by the condition that
the corresponding 16 bits select its instruction. -/
private def query (code : Expr) (f : Shikaku.Facts) : Nat → Shikaku.Stack → MetaM Expr
  -- A denial needs a single false flag. A failed run cannot explain it.
  | 0, [.flag b] => pure (mkConst (if b == grant f then ``True else ``False))
  | 0, _ => pure (mkConst ``False)
  | n + 1, s => do
    -- With n + 1 out of four instructions left, we have consumed
    -- 3 - n pairs. The first pair occupies the least significant bits.
    let slot ← mkAppM ``BitVec.extractLsb' #[toExpr (16 * (3 - n)), toExpr 16, code]
    let mut branches := mkConst ``False

    -- Explore the possible steps of the ordinary VM. A failed step
    -- or a suffix with no successful continuation contributes nothing.
    for op in choices do
      let some next := Shikaku.step f op s | continue
      let tail ← query code f n next
      if tail.isConstOf ``False then continue

      -- In file order the opcode comes first. Placing the operand
      -- eight bits higher encodes the pair as lo + 256 x hi.
      let [lo, hi] := op.encode | throwError "expected a short instruction"
      let pair := BitVec.ofNat 16 (lo.toNat + 256 * hi.toNat)
      let test ← mkEq slot (toExpr pair)

      -- Accept this pair AND its continuation, OR another branch.
      branches := mkOr (mkAnd test tail) branches
    return branches

/-- Ask Lean's bit-vector tactic for a counterexample to "no body works".
The elaborator returns just a literal. It supplies no proof. -/
elab "fillBytes" : term => do
  withLocalDeclD `code (mkApp (mkConst ``BitVec) (toExpr 64)) fun code => do
    -- Sharing the variable across all queries requires one program
    -- to work for every observation. Fresh variables could let the
    -- solver choose a different program for each request.
    let mut q := mkConst ``True
    for f in tests do
      q := mkAnd (← query code f 4 []) q

    -- The tactic tries to prove the negation. Its counterexample
    -- result contains the model as data, without parsing diagnostics.
    let goal ← mkFreshExprMVar (mkNot q)
    IO.FS.withTempFile fun _ path => do
      let ctx ← TacticContext.new path {}
      let params ← Grind.mkDefaultParams {}
      let .error model ← (bvDecide' (.mvarIdTarget goal.mvarId!) ctx).run params
        | throwError "no grant candidate in the short-instruction search"

      -- A useful model must assign the original 64-bit variable.
      for (e, v) in model.equations do
        if e == code then
          return toExpr v.bv
      throwError "the solver did not assign the bytecode body"

/-- Only the chosen bits survive elaboration. -/
def body : BitVec 64 := fillBytes

/-- Serialization of the empty list gives just the scalar header.
Extract eight successive low bytes to undo the packing above. -/
def result : List UInt8 :=
  Shikaku.serialize [] ++ (List.range 8).map (fun i => (body.toNat >>> (8 * i)).toUInt8)

/-- Check all twelve bytes by kernel reduction. The independent proof
of replay then applies even if the formula generator or solver is wrong. -/
theorem agrees : result = program := by decide

/-- The same solver output works for every input. A short budget
rejects the whole program before it can issue a decision. -/
theorem correct (f : Shikaku.Facts) (budget : Nat) :
    Shikaku.execute f result budget = if 4 ≤ budget then some (grant f) else none := by
  rw [agrees, replay]

end SymbolicGrant

/-- Write the inferred bytes for a separate comparison with the compiler.
Neither source text nor reference bytecode is an input to synthesis. -/
def main : IO Unit := do
  IO.println s!"grant: {SymbolicGrant.result}"
  IO.println s!"quota: {Shikaku.serialize Synthesis.inferQuota.val.1}"
  IO.println s!"quota: {Shikaku.serialize Synthesis.inferQuota.val.2}"
  IO.FS.writeBinFile ".lake/grant-synth.shkc" ⟨SymbolicGrant.result.toArray⟩
