import Std

/-!
# Substituting generic arguments before assigning VM slots

In [the lease example](../../../docs/GENERICS.md), the parser reads
`Lease<T>` in a helper and `Lease<JobId>` at a call site. The checker
infers that this call replaces `T` by `JobId`. These trees keep nominal
type names until the checker has verified the call, even when the
compiled code never loads the resource field.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- In `Sample<N>` and `Sample<8>` the argument is a variable or a
natural literal. Give literals their own constructor: a substitution
can replace `N` but must never rewrite 8. The declaration checker
distinguishes type variables from constant variables by position. -/
inductive TypeExpr where
  | var (key : String)
  | num (value : Nat)
  | app (key : String) (args : List TypeExpr)

namespace TypeExpr

-- Compare constructor names and ordered arguments, preserving the
-- distinction between a parameter and a declaration with the same name.
-- Use mutual recursion so every call descends into a subtree or list tail.
mutual
private def same : TypeExpr → TypeExpr → Bool
  | .var a, .var b => a == b
  | .num a, .num b => a == b
  | .app f xs, .app g ys => f == g && sameArgs xs ys
  | _, _ => false

private def sameArgs : List TypeExpr → List TypeExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sameArgs xs ys
  | _, _ => false
end

-- Every successful comparison must agree on shape, names, and all
-- subterms. Conversely, an identical tree agrees at every such step.
-- On lists, compare both the next argument and the remaining suffix.
mutual
private theorem same_iff (x y : TypeExpr) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [same, sameArgs_iff]

private theorem sameArgs_iff (xs ys : List TypeExpr) : sameArgs xs ys = true ↔ xs = ys := by
  cases xs <;> cases ys <;> simp [sameArgs, same_iff, sameArgs_iff]
end

instance : BEq TypeExpr := ⟨same⟩

/-- Generic call checking can use Boolean equality without accepting
two distinct nominal types, even if their VM representations agree. -/
instance : LawfulBEq TypeExpr where
  rfl := (same_iff _ _).mpr rfl
  eq_of_beq := (same_iff _ _).mp

/-- Keep type arguments in diagnostics so that a conflict between
`Lease<JobId>` and `Lease<WindowId>` remains visible. -/
def render : TypeExpr → String
  | .var key => key
  | .num n => toString n
  | .app "[u8;]" [n] => "[u8; " ++ render n ++ "]"
  | .app "[u8;0..=]" [n] => "[u8; 0..=" ++ render n ++ "]"
  | .app key [] => key
  | .app key args => key ++ "<" ++ String.intercalate ", " (args.map render) ++ ">"

instance : ToString TypeExpr := ⟨render⟩

/-- Substitute simultaneously. A replacement belongs to the caller's
scope: if it contains a variable also named `T`, do not substitute
that variable a second time. -/
def subst (s : String → TypeExpr) : TypeExpr → TypeExpr
  | .var key => s key
  | .num n => .num n
  | .app key args => .app key (args.map (subst s))

/-- First replacing a helper's parameters with `s`, then the caller's
with `t`, gives the same type as using the composed replacements once.
For example, `T` can become `Pair<U, U>` before `U` becomes `JobId`. -/
theorem subst_comp (s t : String → TypeExpr) (x : TypeExpr) :
    (x.subst s).subst t = x.subst (fun key => (s key).subst t) := by
  cases x with
  -- A variable is the definition of the composed replacement.
  | var key => simp only [subst]
  | num n => simp only [subst]
  | app key args =>
    -- Substitution preserves the constructor. Combine successive maps
    -- to compare the two computations on each smaller argument.
    simp only [subst, List.map_map]
    apply congrArg (TypeExpr.app key)
    apply List.map_congr_left
    exact fun a _ => subst_comp s t a

/-- A record contributes one node in addition to its arguments.
An unsigned scalar stores a single constant leaf: count its width,
but do not charge again for the `uint` tag. Thus `u64` retains its cost
of one even when normalized to `uint<64>` for structural matching. The
same rule applies to a byte length. The brackets in the two internal
tags cannot occur in a source identifier, so neither tag can shadow a
record. The parser permits only a single constant under each tag. -/
private def headCost (key : String) : Nat :=
  if key == "uint" || key == "[u8;]" || key == "[u8;0..=]" then 0 else 1

/-- Combine argument measurements with `join`. Varying `cost` lets
us charge each parameter for the type or constant replacing it. -/
private def measure (join : List Nat → Nat) (cost : String → Nat) : TypeExpr → Nat
  | .var key => cost key
  | .num _ => 1
  | .app key args => headCost key + join (args.map (measure join cost))

/-- Measuring each replacement at the point where it will be inserted
gives exactly the measurement of the expanded tree. This holds for
both total size and maximum depth. -/
private theorem measure_subst (join : List Nat → Nat) (s : String → TypeExpr) (x : TypeExpr) :
    measure join (fun key => measure join (fun _ => 1) (s key)) x =
      measure join (fun _ => 1) (x.subst s) := by
  -- At a parameter, both sides measure the same replacement. At an
  -- application, both add the same head cost to the argument
  -- measurements. Apply the theorem to each strictly smaller argument.
  cases x with
  | var key => simp only [subst, measure]
  | num n => simp only [subst, measure]
  | app key args =>
    simp only [subst, measure, List.map_map]
    apply congrArg (fun xs => headCost key + join xs)
    apply List.map_congr_left
    exact fun a _ => measure_subst join s a

/-- Number of named types, variables, and constants, counting repeats.
For example, `Pair<JobId, JobId>` has weight three, not two. -/
def weight (x : TypeExpr) : Nat := measure List.sum (fun _ => 1) x

/-- Predict the node count before allocating the substituted tree. -/
def substWeight (s : String → TypeExpr) (x : TypeExpr) : Nat :=
  measure List.sum (fun key => (s key).weight) x

-- A constructor without arguments contributes its own node and no
-- child depth. For other constructors only the longest path matters.
private def maxDepth (ds : List Nat) : Nat := ds.max?.getD 0

/-- Maximum number of nodes from the root to a leaf. Every leaf counts
as one, so `Pair<JobId, JobId>` has depth two. -/
def depth (x : TypeExpr) : Nat := measure maxDepth (fun _ => 1) x

/-- Predict the longest path without constructing the new tree. -/
def substDepth (s : String → TypeExpr) (x : TypeExpr) : Nat :=
  measure maxDepth (fun key => (s key).depth) x

/-- The preflight node count is exact, even for repeated parameters. -/
theorem substWeight_eq (s : String → TypeExpr) (x : TypeExpr) :
    x.substWeight s = (x.subst s).weight := measure_subst List.sum s x

/-- The preflight depth is exact, including nested substitutions. -/
theorem substDepth_eq (s : String → TypeExpr) (x : TypeExpr) :
    x.substDepth s = (x.subst s).depth := measure_subst maxDepth s x

end TypeExpr

end Shikaku.Surface
