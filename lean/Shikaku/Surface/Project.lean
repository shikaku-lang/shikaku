import Shikaku.Surface.Parser

/-!
# Does specializing a call change the type of a field?

In [the lease example](../../../examples/lease.shk), a field
`resource: T` in `Lease<T>` becomes `JobId` at the entry. In general,
the record argument may itself contain caller parameters. Suppose
the helper has `Lease<Pair<U, U>>` and the caller sets `U` to `JobId`.
Selecting the field in the helper and then substituting must yield
the same `Pair<JobId, JobId>` as selecting it at the entry.

[The schema checker](Schema.lean) uses `assignment` both for generic
field access and for the concrete entry layout. Here we prove the
agreement for one projection, assuming arity and scope are correct.
-/

namespace Shikaku.Surface

set_option autoImplicit false

/-- Assign type arguments by position. The fallback makes substitution
total on all names, including those outside the record's scope. -/
def Record.assignment (record : Record) (args : List TypeExpr) : String → TypeExpr :=
  let env := record.generics.keys.zip args
  fun k => (env.lookup k).getD (.var k)

/-- Every variable in a field type must belong to the record. A
constructor introduces no new names, even inside a nested argument. -/
inductive TypeExpr.Scoped (params : List String) : TypeExpr → Prop where
  | var (k : String) (mem : k ∈ params) : Scoped params (.var k)
  | num (n : Nat) : Scoped params (.num n)
  | app (key : String) (args : List TypeExpr)
      (scope : ∀ x ∈ args, Scoped params x) : Scoped params (.app key args)

-- Substitution needs agreement only on the names in scope. At a
-- variable use its membership proof. At a constructor the induction
-- hypothesis gives equality for every argument in order.
private theorem TypeExpr.subst_congr {params : List String} {x : TypeExpr} (scope : x.Scoped params)
    {s t : String → TypeExpr} (agree : ∀ k ∈ params, s k = t k) :
    x.subst s = x.subst t := by
  induction scope with
  | var k mem => simp only [subst, agree k mem]
  | num n => simp only [subst]
  | app key args scope ih =>
    simp only [subst]
    exact congrArg (TypeExpr.app key) (List.map_congr_left ih)

-- Mapping a substitution over the arguments preserves their positions.
-- Equal lengths keep zip from dropping a parameter. At a matching head
-- both lookups select the first argument. Otherwise skip both heads;
-- the shorter lists still have equal lengths and contain the key.
private theorem lookup_subst (names : List String) (args : List TypeExpr)
    (s : String → TypeExpr) (k : String)
    (arity : names.length = args.length) (bound : k ∈ names) :
    (((names.zip args).lookup k).getD (.var k)).subst s =
      ((names.zip (args.map (TypeExpr.subst s))).lookup k).getD (.var k) := by
  induction names generalizing args with
  | nil => simp at bound
  | cons a names ih =>
    cases args with
    | nil => simp at arity
    | cons x args =>
      by_cases h : k = a
      · subst k
        simp
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h]
        exact ih args (by simpa using arity) (by simpa [h] using bound)

/-- Instantiating a field and then specializing the caller agrees with
specializing the record arguments first. Scope and arity exclude the
fallback case where an unbound field variable could be captured. -/
theorem Record.project_subst (record : Record) (args : List TypeExpr) (field : TypeExpr)
    (s : String → TypeExpr) (arity : record.generics.keys.length = args.length)
    (scope : field.Scoped record.generics.keys) :
    (field.subst (record.assignment args)).subst s =
      field.subst (record.assignment (args.map (TypeExpr.subst s))) := by
  -- Composition reduces the claim to agreement of two substitutions.
  -- Lookup by position proves that agreement for each record parameter.
  rw [TypeExpr.subst_comp]
  apply TypeExpr.subst_congr scope
  exact fun k mem => lookup_subst record.generics.keys args s k arity mem

end Shikaku.Surface
