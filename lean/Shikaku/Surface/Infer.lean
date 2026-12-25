import Shikaku.Surface.TypeExpr

/-!
# Inferring type arguments from one predicate call

In [the lease example](../../../docs/GENERICS.md), both formal parameters
have type `Lease<T>`. At a call, `Lease<JobId>` binds `T` to `JobId`.
A second argument of type `Lease<WindowId>` must fail even though both
resources would use the same VM table.

The frontend supplies the callee's generic parameter names and two lists
of [type trees](TypeExpr.lean). The formal trees contain the variables
we can bind. The actual trees belong to the caller and remain fixed.
Matching returns a fresh substitution, with no slot numbers attached.
-/

set_option autoImplicit false

namespace Shikaku.Surface

private abbrev Bindings := List (String × TypeExpr)
private abbrev MatchResult := Except String Bindings

/-- Record the first occurrence of a callee parameter. Later occurrences
must agree on the entire nominal tree. In particular, if the actual
type contains a caller parameter also named `T`, it remains a variable
of the caller. We never look it up as a variable of the callee. -/
private def bindVar (vars : List String) (env : Bindings) (key : String) (actual : TypeExpr) : MatchResult :=
  if vars.contains key then
    match env.lookup key with
    | some known =>
      if known == actual then .ok env
      else .error s!"conflicting types for '{key}': {known} and {actual}"
    | none => .ok ((key, actual) :: env)
  else .error s!"undeclared generic parameter '{key}'"

-- An application must have the same constructor on both sides.
-- Descend into its arguments together, consuming exactly one formal
-- and one actual at each step. A tail left on either side is an error.
-- Reusing the actual subtrees avoids growing a substituted signature
-- just to discover that a later argument conflicts.
mutual
private def matchType (vars : List String) (env : Bindings) : TypeExpr → TypeExpr → MatchResult
  | .var key, arg => bindVar vars env key arg
  | .num n, .num m =>
    if n == m then .ok env else .error s!"expected {n}, got {m}"
  | .app f xs, .app g ys =>
    if f == g then matchTypes vars env xs ys
    else .error s!"expected {f}, got {g}"
  | x, y => .error s!"expected {x}, got {y}"

private def matchTypes (vars : List String) (env : Bindings) : List TypeExpr → List TypeExpr → MatchResult
  | [], [] => .ok env
  | x :: xs, y :: ys =>
    match matchType vars env x y with
    | .ok next => matchTypes vars next xs ys
    | .error msg => .error msg
  | _, _ => .error "wrong number of arguments"
end

/-- Infer all arguments using one environment per call. Even a parameter
with no runtime effect must have a unique interpretation at the call
site. A declaration such as `predicate p<T>(r: Request)` supplies no
evidence for `T` and cannot be called. -/
def infer (vars : List String) (formal actual : List TypeExpr) : Except String (List (String × TypeExpr)) :=
  match matchTypes vars [] formal actual with
  | .error msg => .error msg
  | .ok env =>
    match vars.find? (fun k => (env.lookup k).isNone) with
    | some key => .error s!"cannot infer generic parameter '{key}'"
    | none => .ok env

/-- Later matches may extend the environment, but cannot change a
binding established by an earlier argument. -/
private def Keeps (old new : Bindings) : Prop :=
  ∀ k v, old.lookup k = some v → new.lookup k = some v

private theorem Keeps.trans {a b c : Bindings} (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun k v h => bc k v (ab k v h)

-- The default makes substitution a total function on names.
-- `infer_determined` shows it is unnecessary for declared variables.
private def replace (env : Bindings) (k : String) : TypeExpr := (env.lookup k).getD (.var k)

/-- A successful variable match preserves all previous bindings and
resolves this variable to the actual argument. -/
private theorem bindVar_sound (vars : List String) (env : Bindings) (k : String) (y : TypeExpr)
    (out : Bindings) (ok : bindVar vars env k y = .ok out) :
    Keeps env out ∧ out.lookup k = some y := by
  unfold bindVar at ok
  split at ok
  · split at ok
    · -- Repeated name: structural equality gives actual equality.
      -- Nothing was inserted, so the old bindings are unchanged.
      rename_i old found
      split at ok
      · rename_i heq
        cases ok
        rw [← beq_iff_eq.mp heq]
        exact ⟨fun _ _ h => h, found⟩
      · contradiction
    · -- A fresh name cannot coincide with an earlier binding. Reading
      -- an earlier key therefore skips the new head of the list.
      rename_i fresh
      cases ok
      refine ⟨?_, List.lookup_cons_self⟩
      intro k' v h
      have ne : k' ≠ k := by
        intro eq
        subst k'
        simp [fresh] at h
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, h]
  · contradiction

-- Prove a stronger invariant than matching in the current environment.
-- Each match remains valid in *any* extension that keeps its bindings.
-- This lets us combine the evidence from a list's head with bindings
-- discovered only while matching its tail.
mutual
private theorem matchType_sound (vars : List String) (env : Bindings) (x y : TypeExpr) (out : Bindings)
    (ok : matchType vars env x y = .ok out) :
    Keeps env out ∧ ∀ more, Keeps out more → x.subst (replace more) = y := by
  cases x with
  | var k =>
    -- The extension must still resolve this variable to the same tree.
    rw [matchType] at ok
    obtain ⟨keeps, found⟩ := bindVar_sound vars env k y out ok
    refine ⟨keeps, ?_⟩
    intro more h
    simp [TypeExpr.subst, replace, h k y found]
  | num n =>
    -- The only successful match of a constant leaves the environment
    -- unchanged and fixes the very same constant on the caller side.
    cases y with
    | num m =>
      rw [matchType] at ok
      split at ok
      · rename_i equal
        cases ok
        exact ⟨fun _ _ h => h, fun _ _ => by simp [TypeExpr.subst, beq_iff_eq.mp equal]⟩
      · contradiction
    | _ => simp [matchType] at ok
  | app f xs =>
    -- Equal constructors and matching arguments suffice because
    -- substitution maps over the arguments and preserves the name.
    cases y with
    | var _ | num _ => simp [matchType] at ok
    | app g ys =>
      rw [matchType] at ok
      split at ok
      · rename_i equal
        obtain ⟨keeps, args⟩ := matchTypes_sound vars env xs ys out ok
        refine ⟨keeps, ?_⟩
        intro more h
        rw [TypeExpr.subst, args more h, beq_iff_eq.mp equal]
      · contradiction

private theorem matchTypes_sound (vars : List String) (env : Bindings) (xs ys : List TypeExpr) (out : Bindings)
    (ok : matchTypes vars env xs ys = .ok out) :
    Keeps env out ∧ ∀ more, Keeps out more → xs.map (TypeExpr.subst (replace more)) = ys := by
  -- Two empty lists match under every extension. Unequal lengths
  -- contradict success, leaving only the pair of nonempty lists.
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      rw [matchTypes] at ok
      cases ok
      exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
    | cons _ _ => simp [matchTypes] at ok
  | cons x xs =>
    cases ys with
    | nil => simp [matchTypes] at ok
    | cons y ys =>
      rw [matchTypes] at ok
      split at ok
      · -- The tail extends the head's result from mid to out. Any
        -- further extension of out also extends mid by transitivity.
        rename_i mid first
        obtain ⟨headKeeps, head⟩ := matchType_sound vars env x y mid first
        obtain ⟨tailKeeps, tail⟩ := matchTypes_sound vars mid xs ys out ok
        refine ⟨headKeeps.trans tailKeeps, ?_⟩
        intro more h
        rw [List.map_cons, head more (tailKeeps.trans h), tail more h]
      · contradiction
end

/-- Applying the inferred substitution to the entire formal signature
recovers the caller's actual types in order. This includes arguments
whose payloads the predicate never reads. -/
theorem infer_sound (vars : List String) (formal actual : List TypeExpr)
    (env : List (String × TypeExpr)) (ok : infer vars formal actual = .ok env) :
    formal.map (TypeExpr.subst (fun k => (env.lookup k).getD (.var k))) = actual := by
  -- Success rules out both mismatch and a missing parameter. Apply
  -- the list invariant with the final environment as its own extension.
  unfold infer at ok
  split at ok
  · contradiction
  · rename_i out success
    split at ok
    · contradiction
    · cases ok
      exact (matchTypes_sound vars [] formal actual env success).2 env (fun _ _ h => h)

/-- Every declared type or constant parameter has a binding on success. -/
theorem infer_determined (vars : List String) (formal actual : List TypeExpr)
    (env : List (String × TypeExpr)) (ok : infer vars formal actual = .ok env) :
    ∀ k ∈ vars, ∃ v, env.lookup k = some v := by
  -- A failed search for a missing binding means no member of vars
  -- maps to none. A positive lookup supplies the witness.
  unfold infer at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i allFound
      cases ok
      intro k h
      apply Option.isSome_iff_exists.mp
      apply Option.isSome_iff_ne_none.mpr
      exact mt Option.isNone_iff_eq_none.mpr (List.find?_eq_none.mp allFound k h)

end Shikaku.Surface
