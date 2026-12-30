import Schedule
import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT

/-!
# Can two live slots suffice?

The [Rust scheduler](../rust/shikaku-extensions/examples/schedule.rs)
answers no for the graph in `Schedule`. Reconstruct its clauses from
the graph here. Replay the refutation with Lean's standard LRAT checker.
Also write both bounds in DIMACS so Rust can check that the two encoders
agree, including clause numbering, before regenerating the certificate.

This is an executable cross-check. The separate kernel proof
`Schedule.minimum_iff` derives the optimum directly from the graph.
It needs neither the solver nor the translation to clauses.
-/

set_option autoImplicit false

namespace Schedule.Encoding

open Std.Sat Std.Tactic.BVDecide

/-- A literal names a variable and the Boolean value that makes it true.
Lean numbers variables from zero. DIMACS starts at one. -/
abbrev Lit := Nat × Bool

def neg (x : Lit) : Lit := (x.1, !x.2)

/-- One variable for each unordered pair. Store it at row min(a,b),
column max(a,b) of an eight-column table. Negating it reverses the
precedence relation. Only ask about distinct nodes. -/
def before (a b : Nat) : Lit :=
  (min a b * 8 + max a b, decide (a < b))

/-- In the next square of variables, row t describes the live values
immediately after t executes. Column v represents the result of v. -/
def live (v t : Nat) : Lit := (64 + 8 * t + v, true)

/-- A triangle can cycle in either direction. Forbid both. Since every
distinct pair already has one direction, this enforces transitivity. -/
def ordered : CNF Nat := Id.run do
  let mut f : CNF Nat := .empty
  for a in nodes do
    for b in nodes do
      for c in nodes do
        if a < b ∧ b < c then
          let triangle := [before a b, before b c, before c a]
          f := f.add (.ofLiterals triangle)
          f := f.add (.ofLiterals (triangle.map neg))
  return f

/-- Force each dependency u to precede its user v. When u has executed
and v is pending, the value of u remains live. Expand the implication
u <= t < v → live(u,t) into a clause. At t = u the first condition
is automatic. At t = v the second condition is impossible. -/
def crossing : CNF Nat := Id.run do
  let mut f := ordered
  for v in nodes do
    for u in inputs v do
      f := f.add (.ofLiterals [before u v])
      for t in nodes do
        if t != v then
          let tail := if t == u then [] else [neg (before u t)]
          f := f.add (.ofLiterals (neg (before t v) :: live u t :: tail))
  -- In this particular graph every node except s has a user. Only
  -- s can run last. Its caller keeps that result across the final cut.
  return f.add (.ofLiterals [live output output])

/-- If more than k results survive a cut, some set of k + 1 of them
must be live together. Require at least one absent result for each
such set. Enumerate subsets by increasing eight-bit mask so LRAT
references point at the same clauses as the Rust search. -/
def problem (k : Nat) : CNF Nat := Id.run do
  let mut f := crossing
  for t in nodes do
    for mask in [:256] do
      let subset := nodes.filter fun v => mask.testBit v
      if subset.length == k + 1 then
        f := f.add (.ofLiterals (subset.map fun v => neg (live v t)))
  return f

/-- The executable checker below tests this premise. The implication
concerns the clauses. The graph theorem takes an independent route. -/
theorem unsat_of_check (proof : Array LRAT.IntAction)
    (ok : LRAT.check proof (problem 2) = true) : (problem 2).Unsat :=
  LRAT.check_sound proof (problem 2) ok

end Schedule.Encoding

open Std.Tactic.BVDecide Schedule.Encoding

/-- Run from lean/. A missing contradiction or a different bound
must fail replay. Compare the generated files in the same CI step. -/
def main : IO Unit := do
  let proof ← LRAT.loadLRATProof "lrat/schedule.lrat"
  let two := problem 2
  let three := problem 3
  unless LRAT.check proof two do
    throw <| IO.userError "two-slot LRAT refutation failed"
  if LRAT.check proof.pop two || LRAT.check proof three then
    throw <| IO.userError "invalid schedule certificate passed"
  IO.FS.writeFile ".lake/schedule-2.cnf" two.dimacs
  IO.FS.writeFile ".lake/schedule-3.cnf" three.dimacs
  IO.println s!"Checked {proof.size} LRAT steps for the two-slot bound"
