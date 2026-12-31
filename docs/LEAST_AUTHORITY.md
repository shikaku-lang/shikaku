# Which permissions are unavoidable?

Which permissions must we give someone to meet a request? Consider
all the grants we can issue that satisfy it. A grant in that set
confers *least authority* if it permits only uses that every grant
in the set permits.

## How do we compare two grants?

Fix the request and the set of available grants. Pick a use that
one grant permits and ask whether the other permits it too. If each
grant allows something the other forbids, neither gives less authority
than the other. Counting permissions would miss this distinction.

This is a problem of [choosing a witness](WITNESSES.md#what-a-builder-owes-the-caller)
when several answers work. Shikaku v0.2 checks supplied inputs. The Lean
examples below prove properties of possible issuers outside the VM.

## Choose a role for one read

Alice needs to read one object. The issuer can offer either of two
roles. Which should it issue if it promises the least authority?

| Use | Reader | Auditor |
| --- | --- | --- |
| Read the object | Yes | Yes |
| List objects | Yes | No |
| View history | No | Yes |

Both roles work. Alice can avoid listing by taking Auditor. She can
avoid history by taking Reader. **Each extra permission is avoidable,
but no available role avoids both.** A read-only role would solve the
problem. The issuer cannot invent one.

To check all the examples together, run these commands from `lean/`.

```sh
lake build
sed -n '/^```lean$/,/^```$/p' ../docs/LEAST_AUTHORITY.md |
  grep -v '^```' |
  lake env lean -DwarningAsError=true --stdin
```

## What may the issuer choose?

If Alice specifies an [exact credential body](MODES.md#what-a-proof-would-have-to-establish),
the issuer must preserve it. Suppose she asks for access before tick
100. Changing the deadline to 99 would still admit a test read at tick
98, but it would fail her request at tick 99.

Here Alice specifies the read and leaves the role open. Fix the issuer's
authority, policy, and facts for this request. Call a grant `viable` if
the issuer may issue it and it satisfies the whole request. A [mode](MODES.md)
identifies the fields left open. The host supplies the trusted facts.

Now fix the domain of *uses* we care about. A use `x` pairs a request
with the facts at the time of that request. Include other operations and
future states, using the same domain for every grant. If we compared
only Alice's first read, the two roles would look identical.

Write `allows g x` when the verifier grants use `x` with grant `g`.
The examples use total predicates on admitted inputs. A missing fact or
an exhausted budget cannot serve as evidence that a grant is narrower.
Keep [admission errors](GRAMMAR.md#validation-and-budget) separate from
denials. For stateful protocols, specify which
[histories](PHILOSOPHY.md#check-the-history-including-what-the-caller-learns)
are possible and what each transition leaves behind.

## Minimal and least

Say `g ≤ h` if every use allowed by `g` is allowed by `h`. This is a
*preorder*. Every grant compares to itself, and two implications chain.
Two different credentials can have exactly the same permissions.

- A **minimal** viable grant has no strictly less permissive viable
  alternative. Any viable grant below it must allow the same uses.
- A **least** viable grant is below **every** viable alternative.
  It is unique up to permission equality. Its encoding can still vary.

```lean
import Shikaku.Grant

set_option autoImplicit false
namespace LeastAuthority

variable {Grant Use : Type} (viable : Grant → Prop) (allows : Grant → Use → Prop)

def NoMore (g h : Grant) : Prop :=
  ∀ x, allows g x → allows h x

def Minimal (g : Grant) : Prop :=
  viable g ∧ ∀ h, viable h → NoMore allows h g → NoMore allows g h

def Least (g : Grant) : Prop :=
  viable g ∧ ∀ h, viable h → NoMore allows g h
```

Why do two least grants `a` and `b` permit the same uses? Since `b`
is viable, the leastness of `a` puts `a` below `b`. Exchange their
roles for the reverse implication. It does not matter how either
issuer found its grant.

```lean
theorem Least.sameUses {a b : Grant} (ha : Least viable allows a)
    (hb : Least viable allows b) (x : Use) : allows a x ↔ allows b x :=
  ⟨ha.2 b hb.1 x, hb.2 a ha.1 x⟩
```

Try both definitions on the table. The two roles exhaust the issuer's
choices. A role strictly below Reader would have to give up listing
without adding history. Symmetrically, Auditor would have to give up
history without adding listing.

```lean
namespace Roles
inductive Role where
  | reader | auditor
inductive Request where
  | read | listObjects | history

def permits : Role → Request → Prop
  | _, .read => True
  | .reader, .listObjects => True
  | .auditor, .history => True
  | _, _ => False

def coversRead (r : Role) : Prop := permits r .read

theorem both_minimal (r : Role) : Minimal coversRead permits r := by
  -- Either role covers the read. The other role always adds a use.
  refine ⟨by cases r <;> trivial, ?_⟩
  intro other _ below
  cases r <;> cases other
  · exact below
  · exact False.elim (below .history trivial)
  · exact False.elim (below .listObjects trivial)
  · exact below

theorem no_least : ¬ ∃ r, Least coversRead permits r := by
  -- Each candidate grants a use the other viable role denies.
  rintro ⟨r, _, below⟩
  cases r with
  | reader => exact below .auditor trivial .listObjects trivial
  | auditor => exact below .reader trivial .history trivial
end Roles
```

Counting permissions would give a tie. Breaking it by role name could
make issuance deterministic. Neither step establishes least authority.

## The intersection test

**A least grant permits exactly the uses that every viable grant permits.**
One direction follows from being below every alternative. For the other,
the candidate itself is viable, so it must include every unavoidable use.

```lean
theorem least_iff (g : Grant) :
    Least viable allows g ↔
      viable g ∧ ∀ x, allows g x ↔ ∀ h, viable h → allows h x := by
  constructor
  · rintro ⟨vg, below⟩
    refine ⟨vg, fun x => ?_⟩
    exact ⟨fun gx h vh => below h vh x gx, fun all => all g vg⟩
  · rintro ⟨vg, same⟩
    exact ⟨vg, fun h vh x gx => (same x).mp gx h vh⟩
```

## Can we combine two grants?

**Show me that a least grant exists. Now hand me one.** What
changes between those two requests?

Suppose Reader and Auditor can both view metadata too. Add a third
role that permits only the requested read. No role grants exactly
the two permissions Reader and Auditor share. Yet the new role is least.

The intersection of **all** viable grants still describes the least
authority exactly. For **each pair** we can ask a weaker question.
Can the issuer offer a viable grant below both? It may drop even a
shared permission if the request still succeeds. Order theorists call
this property *downward directedness*.

```lean
def Directed : Prop :=
  ∀ a b, viable a → viable b →
    ∃ m, viable m ∧ NoMore allows m a ∧ NoMore allows m b
```

**For a finite, nonempty family of viable grants, a least grant exists
if and only if every pair has a viable lower bound.** A least grant
itself works for every pair.

The converse even works for an infinite family if we have a finite,
nonempty list `L` of viable grants with one property. For every viable
grant `g`, some member of `L` must lie below `g`. For example, the
read-only role alone covers all three roles above.

Combine the listed grants one at a time. Each intermediate result
must be viable so we can use it in the next step. It need not belong
to the list. Once we have a grant below every list member, the coverage
condition puts it below every viable grant.

### Which results do the rules permit?

In [scalar emission](WITNESSES.md#can-a-checker-produce-a-compiler),
`Emits` relates a tree and a continuation to one instruction list.
Can we use the same idea when the rules leave a choice open?

Read `Combines viable allows L m` as "the grants in `L` can yield
`m`." Each listed grant must be viable. A singleton yields its only
grant. For a longer list, first combine the tail. The result can be
**any** viable lower bound of the head and the tail's result. An
empty list has no derivation.

```lean
inductive Combines (ok : Grant → Prop) (can : Grant → Use → Prop) :
    List Grant → Grant → Prop where
  | one {a : Grant} : ok a → Combines ok can [a] a
  | cons {a b m : Grant} {tail : List Grant} :
      ok a → Combines ok can tail b → ok m →
      NoMore can m a → NoMore can m b → Combines ok can (a :: tail) m
```

Induct on a derivation to prove that every result is viable and
below every listed grant. This bound alone does not guarantee
leastness. Coverage lets us extend it to every viable grant.

```lean
theorem Combines.bound {L : List Grant} {m : Grant}
    (d : Combines viable allows L m) :
    viable m ∧ ∀ g ∈ L, NoMore allows m g := by
  induction d with
  | one va =>
    -- The only listed grant permits all of its own uses.
    refine ⟨va, fun g hg => ?_⟩
    simp only [List.mem_singleton] at hg
    subst g
    exact fun _ hx => hx
  | cons _ _ vm head rest ih =>
    -- For the tail, pass each use through the intermediate grant.
    refine ⟨vm, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact head
    · exact fun x hx => ih.2 g hg x (rest x hx)

theorem Combines.least {L : List Grant} {m : Grant}
    (d : Combines viable allows L m)
    (cover : ∀ g, viable g → ∃ h ∈ L, NoMore allows h g) :
    Least viable allows m := by
  -- A use of m passes through a listed h to any viable g above h.
  obtain ⟨vm, low⟩ := Combines.bound viable allows d
  refine ⟨vm, fun g vg x hx => ?_⟩
  obtain ⟨h, hh, hg⟩ := cover g vg
  exact hg x (low h hh x hx)
```

### Does a derivation exist?

A nonempty list of viable grants suffices if every pair has a
viable lower bound. We need coverage only for the final step from
a bound on the list to a least grant.

```lean
theorem Combines.total (d : Directed viable allows)
    (L : List Grant) (ne : L ≠ []) (sound : ∀ g ∈ L, viable g) :
    ∃ m, Combines viable allows L m := by
  induction L with
  | nil => exact absurd rfl ne
  | cons a tail ih =>
    have va := sound a List.mem_cons_self
    cases tail with
    | nil => exact ⟨a, .one va⟩
    | cons b rest =>
      -- The tail has a result. Use directedness for this pair alone.
      obtain ⟨m, hm⟩ := ih (by simp)
        (fun g hg => sound g (List.mem_cons_of_mem a hg))
      obtain ⟨n, vn, na, nm⟩ := d a m va (Combines.bound viable allows hm).1
      exact ⟨n, .cons va hm vn na nm⟩

theorem least_iff_directed (L : List Grant) (ne : L ≠ [])
    (sound : ∀ g ∈ L, viable g)
    (cover : ∀ g, viable g → ∃ h ∈ L, NoMore allows h g) :
    (∃ g, Least viable allows g) ↔ Directed viable allows := by
  constructor
  · rintro ⟨g, vg, below⟩ a b va vb
    exact ⟨g, vg, below a va, below b vb⟩
  · intro d
    obtain ⟨m, hm⟩ := Combines.total viable allows d L ne sound
    exact ⟨m, Combines.least viable allows hm cover⟩
```

With no viable grants the pair condition holds vacuously. To see why
finite coverage matters, imagine a grant for each natural number `n`.
Every grant permits the read and allows listing from day `n` onward.
The later of any two days gives a grant below both. But delaying
listing one more day always removes a use. There is no least grant.
Pick a day later than every date on a finite list. No listed grant
lies below that day's grant.

## Can we run the proof as a fold?

In the [clock example](#when-the-shortest-grant-really-is-least),
lifetimes 30, 31, and 32 all cover the requested tick. With a fixed
start, the shorter of two viable lifetimes is viable and permits no
more than either. Use `min` to combine them.

```lean
#guard [31, 30].foldr min 32 == 30
#guard [31].foldr min 32 == 31
```

The first fold computes `min 31 (min 30 32)`. The second omits 30.
Its answer is viable and below every listed grant, yet it permits a
read at tick 40 that the omitted grant denies. This is why we check
coverage before claiming least authority.

In general, write the nonempty list as `xs ++ [seed]`. The last grant
starts the fold. The issuer supplies `combine` and proves the
[lower bound requirement](WITNESSES.md#evaluating-a-language-feature)
for every viable pair, including intermediate results outside the list.
One call per remaining grant suffices. First show that the fold
constructs a result allowed by `Combines`. Then apply the same
coverage argument as in the existence proof.

```lean
theorem Combines.foldr (combine : Grant → Grant → Grant)
    (step : ∀ a b, viable a → viable b → viable (combine a b) ∧
      NoMore allows (combine a b) a ∧ NoMore allows (combine a b) b)
    (xs : List Grant) (seed : Grant)
    (sound : ∀ g ∈ xs ++ [seed], viable g) :
    Combines viable allows (xs ++ [seed]) (xs.foldr combine seed) := by
  induction xs with
  | nil => exact .one (sound seed List.mem_cons_self)
  | cons a tail ih =>
    -- The induction hypothesis identifies the actual result of folding
    -- the tail. Its viability lets us apply the contract to this call.
    have va := sound a List.mem_cons_self
    have t := ih (fun g hg => sound g (List.mem_cons_of_mem a hg))
    obtain ⟨v, head, rest⟩ := step a _ va (Combines.bound viable allows t).1
    exact .cons va t v head rest

theorem foldr_least (combine : Grant → Grant → Grant)
    (step : ∀ a b, viable a → viable b → viable (combine a b) ∧
      NoMore allows (combine a b) a ∧ NoMore allows (combine a b) b)
    (xs : List Grant) (seed : Grant)
    (sound : ∀ g ∈ xs ++ [seed], viable g)
    (cover : ∀ g, viable g → ∃ h ∈ xs ++ [seed], NoMore allows h g) :
    Least viable allows (xs.foldr combine seed) := by
  exact Combines.least viable allows
    (Combines.foldr viable allows combine step xs seed sound) cover
```

The traversal is fixed. In `Emits`, the rule also determines the
output once we have the results for the subexpressions. Here the
`cons` rule still leaves `m` open. The issuer's `combine` fills it in.

For the clock, check all three obligations. The grant starts at
tick 10 and must cover tick 39 with a lifetime of at most 32 ticks.
The endpoint is exclusive, so every viable lifetime is at least 30.
That gives us a member of the list below every viable grant.

```lean
open Shikaku in
example :
    Least (fun w => validAt 10 w 39 = true ∧ w ≤ 32)
      (fun w t => validAt 10 w t = true) ([31, 30].foldr min 32) := by
  apply foldr_least
  · -- The shorter interval still covers tick 39 and lies inside both.
    intro a b va vb
    simp only [NoMore, validAt_iff] at *
    refine ⟨by omega, ?_, ?_⟩ <;> intro t ht <;> omega
  · -- All three lifetimes satisfy the request and the cap.
    simp [validAt_iff]
  · -- Every covering lifetime must exceed the age of 29 ticks.
    intro v hv
    refine ⟨30, by decide, ?_⟩
    intro t ht
    simp only [validAt_iff] at *
    omega
```

## Does existence give us a program?

Both arguments use `Combines.least` to turn a derivation and a
cover into a proof of leastness. They differ in how they obtain
the derivation.

- To prove the reverse implication of `least_iff_directed`,
  `Combines.total` uses `Directed` one pair at a time. It proves
  in `Prop` that some result has a derivation.
- In `foldr_least`, `Combines.foldr` gives a derivation for the
  specific result of `xs.foldr combine seed`. The theorem accepts
  **any** function satisfying the contract, even a noncomputable
  one. The clock example runs because we supplied `min`.

Could we derive the first proof from the second? We could use
`Classical.choose` to pick a bound for each viable pair and return
the first input for other pairs. This would give us a `combine`
function in Lean's logic. Expecting that function to run would be
a mistake. Lean erases proofs in `Prop`, and classical choice gives
us no algorithm for finding a bound.

Using `Combines.total` directly keeps `Classical.choice` out of the
existence proof. Both proofs use only propositional extensionality
(`propext`), which turns an equivalence of propositions into an
equality. The guards below make CI fail if either axiom report
changes.

```lean
/-- info: 'LeastAuthority.least_iff_directed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms least_iff_directed

/-- info: 'LeastAuthority.foldr_least' depends on axioms: [propext] -/
#guard_msgs in
#print axioms foldr_least
```

## Can two combinations give different answers?

**The rules can determine the authority without determining the
credential.** Take two derivations, possibly from different lists.
If both lists cover the same viable grants, `Combines.least` makes
each result least. Now `Least.sameUses` applies. Reordering the list,
repeating a grant, or choosing a different viable lower bound at
any step preserves this guarantee.

```lean
theorem Combines.sameUses {L R : List Grant} {a b : Grant}
    (da : Combines viable allows L a) (db : Combines viable allows R b)
    (left : ∀ g, viable g → ∃ h ∈ L, NoMore allows h g)
    (right : ∀ g, viable g → ∃ h ∈ R, NoMore allows h g)
    (x : Use) : allows a x ↔ allows b x :=
  Least.sameUses viable allows
    (Combines.least viable allows da left)
    (Combines.least viable allows db right) x
```

Try replacing permission equality with `a = b`. Suppose a Boolean tag
records which of two forms the issuer used. Both forms permit only
a read. The same list can yield either tag, even though it contains
every possible grant in this model.

```lean
namespace Tags

def accepted (_ : Bool) : Prop := True
def readOnly (_ : Bool) (x : Roles.Request) : Prop := x = .read

-- Either tag preserves the read and grants no additional use.
theorem eitherTag (tag : Bool) :
    Combines accepted readOnly [true, false] tag :=
  .cons (b := false) trivial (.one trivial) trivial (fun _ h => h) (fun _ h => h)

example : ∃ a b, Combines accepted readOnly [true, false] a ∧
    Combines accepted readOnly [true, false] b ∧ a ≠ b :=
  ⟨true, false, eitherTag true, eitherTag false, by decide⟩

-- Even a single listed tag covers both forms. Apply the general
-- theorem to the two different derivations on the full list.
example (x : Roles.Request) : readOnly true x ↔ readOnly false x := by
  have cover : ∀ g, accepted g → ∃ h ∈ [true, false], NoMore readOnly h g :=
    fun _ _ => ⟨true, List.mem_cons_self, fun _ hx => hx⟩
  exact Combines.sameUses accepted readOnly
    (eitherTag true) (eitherTag false) cover cover x

-- These two deterministic procedures disagree on the very same input.
#guard [true].foldr (fun a _ => a) false == true
#guard [true].foldr (fun _ b => b) false == false

end Tags
```

The claim covers the uses represented by `allows`. The tag itself can
still be visible to a caller. For a protocol that signs or compares
bytes, specify the required encoding separately. See the
[three questions about determinism](WITNESSES.md#what-does-deterministic-mean).

## Can Lean derive the combining operation?

**Write the policy. Leave the answer blank.** Can we get
`combine` without writing a rule for each pair of roles? Start
with a search that can fail. Ask Lean to infer a result for each
pair that can occur during issuance.

### What counts as an answer?

The issuer supplies a Boolean eligibility test `ok` and a Boolean
policy `can`. For inputs `a` and `b`, try a candidate `m`. It must be
eligible. For every use `x`, either `m` denies it or both inputs
permit it. This is the implication in `NoMore`, applied twice.

```lean
namespace Synthesis

def fits (ok : Grant → Bool) (can : Grant → Use → Bool)
    (uses : List Use) (a b m : Grant) : Bool :=
  ok m && uses.all (fun x => !(can m x) || (can a x && can b x))
```

To turn a test into a proof about every use, show that the list
contains them all. Otherwise an omitted request or future fact
could hide an extra permission.

```lean
theorem fits_iff (ok : Grant → Bool) (can : Grant → Use → Bool)
    (uses : List Use) (allUses : ∀ x, x ∈ uses) (a b m : Grant) :
    fits ok can uses a b m = true ↔
      ok m = true ∧ NoMore (fun g x => can g x = true) m a ∧
        NoMore (fun g x => can g x = true) m b := by
  -- Separate eligibility from the check for each listed use.
  rw [fits, Bool.and_eq_true_iff, List.all_eq_true]
  constructor
  · rintro ⟨vm, each⟩
    -- If m permits x, the denial branch is false. Both inputs must pass.
    have both (x : Use) (hx : can m x = true) :
        can a x = true ∧ can b x = true := by
      have h : (!(can m x) || (can a x && can b x)) = true :=
        each x (allUses x)
      rw [hx] at h
      exact Bool.and_eq_true_iff.mp h
    exact ⟨vm, fun x hx => (both x hx).1, fun x hx => (both x hx).2⟩
  · rintro ⟨vm, ma, mb⟩
    -- Denials impose no obligation. For a permission, use both bounds.
    refine ⟨vm, fun x _ => ?_⟩
    cases hx : can m x with
    | false => rfl
    | true => rw [ma x hx, mb x hx]; rfl
```

### Change one permission

Return to the [three roles](#can-we-combine-two-grants). Reader
and Auditor both grant metadata access. Initially, neither can
stand in for the other. ReadOnly drops even the shared metadata
permission.

Now give Reader one more permission, viewing history. Auditor
becomes a valid answer for the pair. We try the roles in the
order shown, so Auditor wins over ReadOnly when both work.

| Role | Read | Metadata | List objects | View history |
| --- | --- | --- | --- | --- |
| Reader | Yes | Yes | Yes | Only when `extended` |
| Auditor | Yes | Yes | No | Yes |
| ReadOnly | Yes | No | No | No |

```lean
inductive Role where
  | reader | auditor | readOnly
  deriving DecidableEq

inductive Action where
  | read | metadata | listObjects | history
  deriving DecidableEq

def policy (extended : Bool) : Role → Action → Bool
  | _, .read => true
  | .readOnly, _ => false
  | _, .metadata => true
  | .reader, .listObjects => true
  | .reader, .history => extended
  | .auditor, .history => true
  | .auditor, .listObjects => false

def actions : List Action := [.read, .metadata, .listObjects, .history]

theorem allActions (x : Action) : x ∈ actions := by
  cases x <;> decide
```

A separate issuer rule says whether ReadOnly is available. Every
candidate must also satisfy Alice's request for a read. Searching
in catalog order makes the choice reproducible.

```lean
def eligible (offerReadOnly extended : Bool) (g : Role) : Bool :=
  policy extended g .read && (offerReadOnly || decide (g ≠ .readOnly))

def catalog : List Role := [.reader, .auditor, .readOnly]

def search (offerReadOnly extended : Bool) (a b : Role) : Option Role :=
  catalog.find? (fits (eligible offerReadOnly extended)
    (policy extended) actions a b)
```

### Which pairs need an answer?

Withdraw ReadOnly but let Reader view history. Auditor is now
least among the eligible roles. Requiring a bound for every pair
would still reject this policy. Nothing we can issue is below
ReadOnly, and ReadOnly cannot occur in a fold of eligible roles.

```lean
example : search false true .reader .auditor = some .auditor := rfl
example : search false true .reader .readOnly = none := rfl
```

There are three settings to support. Either the issuer offers
ReadOnly, or Reader has history access, or both. The
[remaining setting](#what-if-the-search-fails) has two eligible
roles with no viable bound.

### Who writes the table?

`List.foldr` takes a total operation. Its proof only needs a
successful search when **both inputs are eligible**. Put those
premises inside the proof attached to each result. The
function can then choose a role by cases without checking
eligibility at runtime.

```lean
set_option trace.compiler.ir.result true in
def build (offer extended : Bool) (ok : (offer || extended) = true)
    (a b : Role) :
    {m : Role // eligible offer extended a = true →
      eligible offer extended b = true →
      search offer extended a b = some m} := by
  cases offer <;> cases extended
  · -- Neither setting holds, contradicting the policy precondition.
    exact absurd ok (by decide)
  all_goals
    -- Keep a as the default for pairs the fold can never encounter.
    cases _ha : a <;> cases b <;>
      first
      | exact ⟨_, fun _ _ => rfl⟩
      | exact ⟨a, fun va _ => absurd va (by decide)⟩
      | exact ⟨a, fun _ vb => absurd vb (by decide)⟩

#print build

set_option trace.compiler.ir.result true in
def combine (offer extended : Bool) (ok : (offer || extended) = true)
    (a b : Role) : Role :=
  (build offer extended ok a b).val

-- With ReadOnly available, changing one permission changes the answer.
example : combine true false rfl .reader .auditor = .readOnly := rfl
example : combine true true rfl .reader .auditor = .auditor := rfl
```

The first alternative leaves the role blank. To accept `rfl`, Lean
must reduce the search to `some m` and infer `m`. The other two
alternatives must refute an eligibility premise before they can
return the first input. If an eligible pair has no answer, all
three alternatives fail.

The induction in `Combines.foldr` supplies both premises at every
step, including for intermediate results. The equality then tells
us which role passed the test. Apply `fits_iff` to obtain the bounds.

```lean
theorem step (offer extended : Bool) (ok : (offer || extended) = true)
    (a b : Role) (va : eligible offer extended a = true)
    (vb : eligible offer extended b = true) :
    eligible offer extended (combine offer extended ok a b) = true ∧
    NoMore (fun g x => policy extended g x = true) (combine offer extended ok a b) a ∧
    NoMore (fun g x => policy extended g x = true) (combine offer extended ok a b) b := by
  have found : catalog.find? (fits (eligible offer extended)
      (policy extended) actions a b) = some (combine offer extended ok a b) :=
    (build offer extended ok a b).property va vb
  exact (fits_iff (eligible offer extended) (policy extended) actions
    allActions a b (combine offer extended ok a b)).mp (List.find?_some found)
```

### Can the fold change the issued grant?

Start with Reader. Combine it with Auditor, then with ReadOnly
if available. Check that the list including the seed contains
exactly the eligible roles. This proves both that each input is
eligible and that every eligible role covers itself.

```lean
def inputs (offer : Bool) : List Role :=
  if offer then [.readOnly, .auditor] else [.auditor]

theorem listed (offer extended : Bool) (g : Role) :
    g ∈ inputs offer ++ [Role.reader] ↔ eligible offer extended g = true := by
  cases offer <;> cases extended <;> cases g <;> decide

def issue (offer extended : Bool) (ok : (offer || extended) = true) : Role :=
  (inputs offer).foldr (combine offer extended ok) .reader

theorem issue_least (offer extended : Bool) (ok : (offer || extended) = true) :
    Least (fun g => eligible offer extended g = true)
      (fun g x => policy extended g x = true) (issue offer extended ok) := by
  unfold issue
  apply foldr_least
  · exact step offer extended ok
  · exact fun g => (listed offer extended g).mp
  · exact fun g vg => ⟨g, (listed offer extended g).mpr vg, fun _ hx => hx⟩

#guard issue true false rfl == Role.readOnly
#guard issue true true rfl == Role.readOnly
#guard issue false true rfl == Role.auditor
```

With history enabled, the first call turns Reader into Auditor.
Offering ReadOnly adds one more call, which drops history and
metadata. Withdrawing it leaves Auditor as the final answer.

Must a least grant already occur in the list? If `g` is least,
coverage gives a listed `h` below `g`. Since `h` is viable, `g` is
also below `h`. So every viable cover contains a grant with the
least permissions. The fold can still choose a different encoding.

### What if the search fails?

A failed definition alone would prove nothing. Withdraw ReadOnly
and restore the original permissions. The search now fails for
Reader and Auditor. To conclude that *no* viable bound exists,
we must account for every possible grant. Here we can check
catalog membership by cases.

```lean
theorem notDirected :
    ¬ Directed (fun g => eligible false false g = true)
      (fun g x => policy false g x = true) := by
  -- Directedness would give a viable bound for these two viable roles.
  intro d
  obtain ⟨m, good⟩ := d .reader .auditor rfl rfl
  have pass := (fits_iff (eligible false false) (policy false)
    actions allActions .reader .auditor m).mpr good

  -- An exhaustive miss rules out that very candidate.
  have miss : catalog.find? (fits (eligible false false) (policy false)
      actions .reader .auditor) = none := rfl
  exact (List.find?_eq_none.mp miss) m (by cases m <;> decide) pass
```

Together these cases give an exact test for this policy family.
Two eligible roles always have a viable bound precisely when
ReadOnly is available or Reader has history access. For the
forward direction, exclude the one failing configuration. For the
reverse direction, the derived operation supplies the witness.

```lean
theorem directed_iff (offer extended : Bool) :
    Directed (fun g => eligible offer extended g = true)
      (fun g x => policy extended g x = true) ↔
    (offer || extended) = true := by
  constructor
  · intro d
    cases offer <;> cases extended
    · exact absurd d notDirected
    all_goals rfl
  · intro ok a b va vb
    exact ⟨combine offer extended ok a b, step offer extended ok a b va vb⟩
```

Now keep all three roles but omit listing from the tests. The
search returns Reader, which grants a use that Auditor denies.
We cannot supply `allUses` for this list.

```lean
example : catalog.find? (fits (eligible true false) (policy false)
    [.read, .metadata, .history] .reader .auditor) = some .reader := rfl

example : ¬ NoMore (fun g x => policy false g x = true) .reader .auditor := by
  intro below
  have bad : false = true := below .listObjects rfl
  cases bad

end Synthesis
```

### How much work did we move into Lean?

The policy determines which uses each role permits. The issuer
still specifies eligibility and the tie-break. We supplied finite
domains and a generic search. With ReadOnly available, there are
18 eligible ordered pairs across the two policies. With ReadOnly
withdrawn and history enabled, only four of nine pairs are eligible.
The other five branches can return the first input because the
fold never calls them.

Inspect `#print LeastAuthority.Synthesis.build` to see the inferred
roles. The scoped compiler traces show the intermediate code for
`build` and `combine` separately. A call to `build` in the wrapper
alone cannot tell us whether a search runs. Look for case dispatch
and role values in `build`. The proof checks the result, independently
of how the compiler implements it.

For one fixed policy with `n` roles and `u` uses, there are `n * n`
ordered pairs. Each search tries at most `n` candidates and checks
at most `u` uses per candidate. That gives at most `n * n * n * u`
use checks in the search algorithm. This counts neither eligibility
tests nor the work Lean does to check the proof.

The table grows quadratically even for a small policy. This experiment
builds a reusable pair operation. For one fixed request we can also
[search directly for a least grant](WITNESSES.md#can-the-ordering-be-a-predicate).
For a 64-bit lifetime we would want a formula like `min`. Enumerating
pairs of lifetimes would be impractical.

## How to refute a claim of least authority

For a viable candidate `g`, find one use `x` it permits and one viable
alternative `h` that denies that use. Even an incomparable alternative
can refute the claim. We never have to show that `h` is better overall.

```lean
theorem least_iff_no_counterexample {g : Grant} (vg : viable g) :
    Least viable allows g ↔
      ¬ ∃ x h, allows g x ∧ viable h ∧ ¬ allows h x := by
  constructor
  · rintro ⟨_, below⟩ ⟨x, h, gx, vh, denied⟩
    exact denied (below h vh x gx)
  · intro none
    refine ⟨vg, ?_⟩
    intro h vh x gx
    -- A denial here would supply all parts of the counterexample.
    apply Classical.byContradiction
    exact fun denied => none ⟨x, h, gx, vh, denied⟩
```

Every least solution must deny each use exposed this way. That gives
us a [counterexample-guided search](WITNESSES.md#how-would-we-automate-the-search).

1. Try Reader. Auditor witnesses that listing is avoidable. Exclude
   all candidates that permit listing.
2. Try Auditor. **Keep Reader as a possible counterexample.** It still
   witnesses that history is avoidable. Exclude candidates that permit
   history too.
3. Both roles are gone. We have viable grants and a proof that no least
   one exists. If the issuer can also offer read-only access, it survives
   both exclusions and is below every role.

Only the candidate set shrinks. Always compare against the original
viable grants. Otherwise step 2 could incorrectly declare Auditor least.

For finite encodings, try finding counterexamples at small widths first.
Recheck them at full width before excluding candidates. To establish
least authority we need a proof over the full domain, such as a checked
proof that the counterexample query is unsatisfiable. A timeout leaves
the question open. Distinguish that outcome from both an impossible
request and a feasible request with no least grant.

## When the shortest grant really is least

Return to [the clock](WITNESSES.md#how-long-must-a-grant-last). Fix the
start at tick 10, the requested tick at 39, and the lifetime cap at 32.
Only the lifetime is open.

| Lifetime | All permitted ticks | Permitted ticks from 39 onward |
| ---: | --- | --- |
| 30 | 10 through 39 | 39 |
| 31 | 10 through 40 | 39 and 40 |
| 32 | 10 through 41 | 39 through 41 |

Why does minimizing a number work here? Every interval starts at the
same tick. Increasing the lifetime can only add uses. The existing
[`shortest_spec`](../lean/Shikaku/Grant.lean) gives a lower bound on
every covering lifetime. [`validAt_iff`](../lean/Shikaku/Time.lean)
turns that bound into inclusion of the half-open intervals.

```lean
open Shikaku Shikaku.Grant

theorem least_lifetime {s now cap w : Nat} (h : shortest s now cap = some w) :
    Least (fun v => validAt s v now = true ∧ v ≤ cap)
      (fun v t => validAt s v t = true) w := by
  -- The returned lifetime respects the cap and covers the requested tick.
  have spec := shortest_spec s now cap
  rw [h] at spec
  obtain ⟨bounded, covers⟩ := spec
  refine ⟨⟨(covers w).mpr (Nat.le_refl _), bounded⟩, ?_⟩

  -- A longer interval with the same start contains every tick in ours.
  intro v hv t ht
  have le := (covers v).mp hv.1
  rw [validAt_iff] at ht ⊢
  omega
```

The exclusive endpoint is one tick after the requested tick. Of the
present and future ticks, only the present tick qualifies. Several
reads could still occur within it. For single use the host must also
[account for consumption](PHILOSOPHY.md#check-the-history-including-what-the-caller-learns).

```lean
theorem only_now {s now cap w : Nat} (h : shortest s now cap = some w)
    (t : Nat) (future : now ≤ t) : validAt s w t = true ↔ t = now := by
  -- Success gives s ≤ now and w = now - s + 1. Coverage then requires
  -- t < now + 1, which together with now ≤ t forces t = now.
  unfold shortest at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [validAt_iff]
    omega
  · contradiction

#guard shortest 10 39 32 == some 30
#guard validAt 10 30 39 && !validAt 10 30 40
end LeastAuthority
```

## What would Alice have to prove?

In [proof-carrying authorization](INFLUENCES.md#proof-carrying-authorization),
Alice can supply evidence that a policy permits a particular read.
Either role in our table would support that conclusion. Even the
shortest proof of the read could use a grant with extra permissions.

The issuer has a different obligation if it promises least authority.
For the clock, Lean can discharge it once for the whole family of
requests. The issuer then uses the [direct calculation](../lean/Shikaku/Grant.lean)
and the verifier runs the ordinary grant check. A more general issuer
could search for a grant and supply evidence that no counterexample
exists. The verifier would have to know which policy, comparison
domain, and issuance constraints that evidence covers.

Keep the search in Lean. This experiment adds no proof format, runtime
solver, or new instruction to the Shikaku VM.
