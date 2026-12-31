# Generics and parametric polymorphism

A generic declaration leaves part of a type for its caller to fill in.
In [Shikaku v0.2](GRAMMAR.md#generic-declarations), a record or a
predicate can take a type parameter such as `T`. A predicate that works
uniformly for every allowed choice of `T` is *parametrically polymorphic*.

## What can a predicate assume about `T`?

A lease names a resource and says when the lease ends. Jobs and time
windows have different types of identifiers, but both kinds of lease
have a deadline. We can compare the deadlines without knowing how to
compare the resources.

We also want to rule out a mistake. Two job leases are fine, and
so are two window leases. Passing one of each should fail at
compile time. Can we enforce that rule without generating a single
instruction to read a resource ID?

## Compare two leases

In the [lease policy](../examples/lease.shk), the record and the
predicate each declare their own `T`. Look for the two places where
the predicate uses its type parameter and the one field it reads
from each lease.

```rust
struct JobId(id);
struct WindowId(id);
struct Timestamp(u64);

struct Lease<T> {
    resource: T,
    until: Timestamp,
}

predicate expires_no_later<T>(a: Lease<T>, b: Lease<T>) {
    require a.until <= b.until;
}
```

A job lease and a window lease can have identical bytes. Passing one of
each to `expires_no_later` is still a type error. Both occurrences
of `T` must agree at compile time. The VM reads only the deadlines.
Two different jobs are fine because both identifiers have type `JobId`.
To permit cross-type comparisons, the author could instead write
`expires_no_later<A, B>(a: Lease<A>, b: Lease<B>)`. Reusing `T` is
what imposes the constraint.

There are two separate features here. `Lease` is a **type constructor**:
applying it to `JobId` gives the type `Lease<JobId>`.
`expires_no_later<T>` is a **polymorphic predicate**. A schema compiler
only needs the former. Shikaku can use both. Neither requires a
sum type: the entire example uses records and scalars.

The proposed Proofbuf integration would share the data declarations,
type checker, and substitution rules. For each concrete root, both
compilers should see the same tree of named fields and types. Proofbuf
would add wire annotations to recognize and encode that tree. Shikaku
checks the policy before reducing the fields it reads to VM loads.
Neither layout dictates the other.

## Questions for the MVP

| Question | Shikaku and the proposed Proofbuf mapping |
| --- | --- |
| What could the projects share? | Named scalars, nested records, and fixed-arity type constructors. |
| What can replace `T`? | A scalar, a fully applied record, or an enclosing type parameter. No bare constructors or defaults. |
| What can replace `const N: nat`? | A decimal word literal or an enclosing constant parameter. A width must be 1 through 64. |
| When are types equal? | Same declaration and recursively equal arguments. Matching layouts are insufficient. |
| How much inference? | Check generic predicates once for arbitrary types. Infer substitutions only at calls. Require concrete entry points. |
| What survives on the wire? | Proofbuf field numbers, criticality, and concrete wire types. Neither type arguments nor Shikaku slot numbers are serialized as metadata. |
| Are sum types a prerequisite? | No. The lease needs only records and scalars. Using an [enum](ENUMS.md) as a field is still future work. |
| Who interprets a caveat? | A concrete predicate chosen by local policy. Defer implicit instance search and module parameters. |
| What bounds compilation? | Reject declaration cycles. Budget expansion separately from VM execution. |

The [acceptance criteria](#acceptance-criteria) cover the compiler,
the existing VM, and an independent Proofbuf experiment. Shikaku does
not yet generate codecs or accept wire annotations.

## One example, two consumers

Complete the opening example with this entry predicate and its bindings:

```rust
predicate check(x: Lease<JobId>, y: Lease<JobId>) {
    require expires_no_later(x, y);
}

entry check {
    x.resource = id:3;
    x.until = word:0;
    y.resource = id:4;
    y.until = word:1;
}
```

### Shikaku: check before erasing

Match the first formal type `Lease<T>` against `Lease<JobId>`. This fixes
`T = JobId` for this call. Check the second argument with that same
substitution. Changing only `y` to `Lease<WindowId>` must fail here.
A **separate call** on two window leases is fine.

From `lean/`, compile and inspect the complete example:

```sh
lake build
lake env lean --run Main.lean compile ../examples/lease.shk ../lease.shkc
lake env lean --run Main.lean inspect ../lease.shkc
```

The result is identical to `(le word:0 word:1)`, three instructions
with peak stack depth two:

```text
53 48 4b 01 02 00 02 01 0b 00
```

Both resource bindings are mandatory at the entry, but neither produces
a load. The [Rust backend](DESIGN.md#specializing-a-fixed-program)
therefore needs two words and **zero** identifiers. Losing a type error
because a field is unused would be a compiler bug.

From `rust/`, compare the emitted bytes to the literal in the
[VM test](../rust/tests/lease.rs) and try equal deadlines:

```sh
SHIKAKU_LEASE_FILE=../lease.shkc cargo test --locked --test lease
cargo run --locked --example eval -- ../lease.shkc --words 42,42 --budget 3
```

### Proofbuf: substitute before choosing a wire type

For a concrete experiment, assign `resource` field number 0 and `until`
field number 1, both critical. Map `id` to exactly 16 bytes and
`Timestamp` to an unsigned integer. These are proposed schema
choices. The VM's `id:3` has no bearing on the number 0.

Use deadline 42 and compare three instantiations. Let `Principal` wrap
`u64`, and let `Job` contain just `id: JobId` at critical field 0.
In this table `I` stands for sixteen bytes of hex `11`.

| Instance and resource | Proofbuf bytes (hex) | Length |
| --- | --- | ---: |
| `Lease<Principal>`, 7 | `15 0f 35 55` | 4 |
| `Lease<JobId>`, I | `19 21 I 35 55` | 20 |
| `Lease<Job>`, a record containing I | `1d 25 19 21 I 35 55` | 22 |

The [field header][header] is `(number << 4) | (critical << 3) | wire_type`.
Field 0 uses wire type 2, 4, or 6. That gives header values 10, 12, or
14. For these small values [vint64][vint] encodes `n` as `2*n + 1`,
hence the three different first bytes. The nested record has an 18-byte
body, so its length byte is `25` hex. The common suffix is field 1
followed by 42.

The [compiler tests](../lean/Check.lean) check the nominal leaves of
all three instances. A [separate Rust test](../tests/proofbuf/src/lib.rs)
compares a generic encoder and decoder with concrete [Proofbuf
derives][derive]. It checks exact bytes, round trips, structured digests,
and rejection of a message in a scalar slot and vice versa. Proofbuf
0.0.1 supports fixed byte arrays in enum variants. For the direct ID,
the test reads two derived fields through one decoder so no additional
message boundary changes the digest.

Run this experiment from the repository root:

```sh
cargo test --locked --manifest-path tests/proofbuf/Cargo.toml
```

The two layout rules differ deliberately:

- Shikaku binds `x.resource.id` to one slot for `Lease<Job>`.
- Proofbuf retains the nested message boundary, even for a one-field
  record. Only a scalar wrapper inherits its underlying representation.

A schema must fix the top-level type, stable field numbers, criticality,
and bounds. Infer the wire type **after** substitution. Reject a conflict
with an explicit wire annotation. Instantiating a generic and spelling out
its fields by hand must give the same encoding and structured digest for
the same values and annotations. Changing the chosen argument of an
already deployed field is not automatically compatible.

Conversely, `JobId` and `WindowId` have the same encoding here. An
authenticated protocol that needs to distinguish them must bind the
purpose or schema in its authenticated context. A source type name is
neither present on the wire nor evidence that a signature verified.

## What to borrow from Cap'n Proto

[Cap'n Proto's generic types][cap-generics] solve a different layout
problem. A user-defined `Box(T)` has a pointer slot for `T`. Changing
the pointed-to type can preserve the layout of the box. Built-in
`List(UInt64)` is legal; a user-defined `Box(UInt64)` is not. This
restriction is reasonable for direct access to a fixed layout. Proofbuf
can select a wire type after substitution. Forcing an extra wrapper
around `Principal` would serve no layout constraint here.

| Cap'n Proto choice | Decision for Shikaku and Proofbuf |
| --- | --- |
| Substitution gives the same wire encoding as a hand expansion. | **Keep.** Make this a compatibility test, including the digest. |
| The schema records parameter bindings in a [`Brand`][brand], including inherited scopes. | **Simplify.** Track declaration identity plus ordered arguments in the compiler. Start with top-level declarations only. |
| Omitted arguments stand for `AnyPointer`. | **Reject.** A bare `Lease` is a type error. Inference at a predicate call must still determine every parameter. |

## Constant parameters

The [counter policy](../examples/counter.shk) asks whether a device
reported more events in the second snapshot. The two samples must use
the same counter width:

```rust
struct Sample<const N: nat> { count: uint<N> }

predicate advanced<const N: nat>(before: Sample<N>, after: Sample<N>) {
    require before.count < after.count;
}

predicate check(a: Sample<8>, b: Sample<8>) {
    require advanced(a, b);
}
```

Here `N` stands for a natural number and `uint<N>` stands for a type.
The field requires `1 <= N <= 64`. A caller passing its own constant
on to `Sample` inherits that constraint. A declaration containing
`Sample<65>` fails even if no requirement reads the field. The bound
comes from the use as a width, not from `nat` itself. The compiler
accepts natural constants up to `2^64 - 1` in positions with no
stricter constraint.

At the call, matching `Sample<N>` against `Sample<8>` fixes the
predicate's `N` to 8. The second parameter must agree. Changing
only `b` to `Sample<16>` fails: comparing integers of different
widths by value does not make their enclosing record types equal.
`Sample<u8>` is also invalid because `u8` is a type, not a number.

Inside `advanced`, the compiler knows the two fields are unsigned,
but their common width is still unknown. A comparison to 1 would work
at every width. A comparison to 2 would fail at one bit. The latter
is a type error even if the only call supplies eight-bit inputs.

At the concrete entry, the host supplies two words and no width
argument. The comparison needs two loads and a test. Each of the
two [range checks](ARITHMETIC.md#narrow-inputs) adds four instructions,
for `3 + 2 * 4 = 11` total. Inputs 254 and 255 allow. Inputs 255 and
256 deny: the comparison succeeds, but the second word exceeds 255.
This is ordinary ordering, not a wraparound counter.

For the [fingerprint example](../examples/fingerprint.shk), matching
`FingerprintCheck<N>` against `FingerprintCheck<64>` would infer 64
even for an empty candidate. A byte count alone need only fit a word.
If a field also uses `uint<N>`, the width constraint still applies.

A helper accepting `Box<[u8; N]>` cannot take `Box<[u8; 0..=N]>`,
even at zero. Structural matching checks the constructor as well as
the argument. A helper accepting `Box<T>` may receive either, but
cannot apply `len` to a field of unconstrained type `T`.

## What the type checker must establish

```rust
// Both requirements must fail to type-check for arbitrary T.
predicate invalid<T>(a: Lease<T>, b: Lease<T>) {
    require a.resource == b.resource;
    require a.resource.job == b.resource.job;
}
```

A type parameter denotes one complete type, fixed but unknown inside the
definition. The first line assumes equality, which v0.2 only supplies for
[compatible words and identifiers](TYPES.md#how-the-frontend-checks-a-predicate).
The second assumes a field. Neither assumption follows from `T`,
even if every caller happens to use a suitable type.

1. **Resolve declarations.** Give each parameter a local identity. Check
   names, arities, and field types before layout. Permit `Lease<Lease<JobId>>`,
   but reject a declaration such as `struct Bad<T> { next: Bad<Lease<T>> }`.
   Check cycles between declarations, not just repeated concrete types.
2. **Check predicates once.** Quantify type variables only at the outer
   declaration (rank 1). Keep positional calls and existing record and
   enum parameters. For generic parameters like `a: Lease<T>`, require
   a known outer record constructor in the first implementation.
   Match each callee's fresh variables against the caller's types, holding
   the caller's own variables fixed. Reject conflicting or undetermined
   substitutions. No implicit conversions, overload search, partial type
   applications, or runtime predicates as arguments.
3. **Instantiate from a concrete root.** Proofbuf starts from a named
   schema instance; Shikaku starts from a nongeneric entry predicate.
   The [parser][parser] separates the parameter name from its field
   path so a call can rename `a` to `x` without losing `resource.id`.
   Assign each leaf a unique slot in its table, even if unused. Preserve
   [explicit enum selectors](GRAMMAR.md#enum-bindings) and keep payload
   binders local to their match arms. A fresh scope per call preserves
   the caller's slots, requirement order, and grouping.
4. **Bound the work.** Acyclic `Duo<T> { left: T, right: T }` nested
   ten times already has 1,024 leaves. The [compiler budgets](DESIGN.md#named-requirements)
   bound type expansion and call expansion independently of the
   [VM limits](GRAMMAR.md#validation-and-budget). The entry walk stops
   at the 257th scalar of any one sort, including unread fields.
   Proofbuf needs separate byte, nesting, and element budgets.

## What Lean can do for us

Suppose a helper uses `Lease<T>`. A generic caller binds `T` to
`Pair<U, U>`; its entry binds `U` to `JobId`. Both paths to the
concrete type must give `Lease<Pair<JobId, JobId>>`. This is ordinary
first-order substitution. We can state the rule without introducing a
general unifier or a type-level evaluator.

[Mathlib's first-order terms][terms] have just the right shape for
**type expressions**. A variable identifies a parameter. A symbol of
arity `a` takes exactly `a` terms. For our purposes, symbols identify
declarations: `JobId` and `WindowId` are different symbols of arity 0,
`Lease` has arity 1, and `Pair` has arity 2.

Here is a small model using only Lean's `Init`. In `Ty K n`, `K` is
the family of symbols indexed by arity, and `n` counts the parameters
in scope. Since `Fin 0` has no inhabitants, a `Ty K 0` has no free
parameters. The `Fin` indices are internal to Lean.

```lean
import Init

namespace TypeExample

-- The index of a symbol determines how many arguments it takes.
inductive Ty (K : Nat → Type) (n : Nat) where
  | param : Fin n → Ty K n
  | app {a : Nat} : K a → (Fin a → Ty K n) → Ty K n

variable {K : Nat → Type} {k m n : Nat}

-- Each of n parameters maps to a type with m parameters in scope.
def Ty.subst (s : Fin n → Ty K m) : Ty K n → Ty K m
  | .param i => s i
  | .app c ts => .app c (fun j => (ts j).subst s)

-- Instantiating a helper inside a generic caller and then closing
-- the caller is equivalent to composing the two substitutions first.
theorem Ty.subst_comp (s : Fin n → Ty K m) (t : Fin m → Ty K k) (x : Ty K n) :
    (x.subst s).subst t = x.subst (fun i => (s i).subst t) := by
  induction x with
  -- At a parameter, both sides look up i in s and substitute t in
  -- the result. They agree by the definition of substitution.
  | param i => rfl
  | app c ts ih =>
    -- Substitution preserves the constructor c. The induction hypothesis
    -- equates each pair of arguments. Function extensionality turns those
    -- pointwise equalities into equality of the two argument lists.
    simp only [subst]
    exact congrArg (Ty.app c) (funext ih)

end TypeExample
```

To replay the proof, save the block as `Subst.lean` and run
`lake env lean Subst.lean` from `lean/` with the file in that directory.

This proves composition of substitutions. It does not prove that the
compiler selected the right symbols or substitutions. The proof is
independent of how fields are laid out. Compare Mathlib's [substitution
operation][subst] and [interpretation of substitution][realize].

The [executable type trees](../lean/Shikaku/Surface/TypeExpr.lean)
use names and ordered lists so equality is decidable by structural
comparison. [Schema checking](../lean/Shikaku/Surface/Schema.lean)
checks arity and scope separately. All proofs use the [pinned Lean
toolchain](../lean/lean-toolchain) and its standard library.

- `TypeExpr.subst_comp` proves the composition rule above for the actual
  implementation. `substWeight_eq` and `substDepth_eq` prove its size
  and depth predictions exact before expansion.
- [`infer_sound` and `infer_determined`](../lean/Shikaku/Surface/Infer.lean)
  prove that successful inference reconstructs the actual signature and
  assigns every declared parameter.
- [`Record.project_subst`](../lean/Shikaku/Surface/Project.lean) proves,
  given scope and arity, that projecting one field and then specializing
  the caller agrees with specializing the arguments first.
- [`Lease.checked`](../lean/Shikaku/Lease.lean) proves the deadline
  comparison for the ten bytes above at budget three, for arbitrary
  resources of the same type. Compilation of the file to those bytes
  is tested separately. See [the audit guide](AUDIT.md).

| Lean resource | Design consequence |
| --- | --- |
| [Certified type checker][checker] and [typed interpreter][interp] | Check raw names and arities first. Return checked syntax with evidence, preserving nominal information until after type checking. |
| [Mathlib's term syntax][terms] | Borrow the substitution model. Consider a dependency if we need its interpretation theorems for more than these type expressions. |
| [`Std.Tactic.Do` and `mvcgen`][mvcgen] | If proving loops over scopes and expansion budgets becomes tedious, generate verification conditions for those loops. Keep the substitution proof structural. |

Use only top-level type parameters in the MVP. Substitution then never
crosses an inner type binder. At a call, only the callee's parameters
are unknown. Matching a pattern against a known type is enough; we need
neither full Hindley-Milner inference nor Lean's own elaborator as part
of the language specification.

The next proof is **preservation**: replacing parameters by well-formed
types preserves a well-typed predicate body. After that, prove that
lowering a closed instance agrees with evaluating its source requirements
under the same leaf bindings. [`specialize_correct`](../lean/Shikaku/Specialize.lean)
starts from bytecode and does not prove these frontend properties.
Report expansion-budget exhaustion separately from a type error.

## Macaroons: data versus interpretation

```rust
// A future library type. The bound is a separate schema feature.
struct Macaroon<C> {
    identifier: Identifier,
    caveats: BoundedList<C, 32>,
    tag: Mac,
}
```

In `Macaroon<Caveat>`, the **type argument** fixes the vocabulary.
Each **value** chooses one of the variants in the existing
[caveat policy](../examples/caveat.shk), such as `ReadOnly` or
`ExpiresAt(100)`. The **sequence** lets one
credential mix those restrictions. Do not create a different macaroon
type for every possible sequence of restrictions.

A verifier must check every caveat. What can a generic verifier assume
about `C`? By itself, nothing that says how to evaluate it. The first
application can call the concrete `satisfied(Caveat, Request)` directly.
If two applications need the same verifier logic, try an explicit
binding before introducing implicit trait resolution:

```text
// Library requirement, then an illustrative local instantiation.
predicate accepts(c: C, f: F);
instantiate Macaroons with
    C = Caveat, F = Request, accepts = satisfied;
```

The local policy selects the predicate. The credential supplies data.
Resolve the binding before checking the final call graph and budget.
A future native implementation would also need an explicit specification
and evidence that the implementation meets it. A matching type alone
does not provide that evidence.

Shikaku v0.2 already matches a concrete enum with scalar payloads.
With generic enums, a library could parameterize the payloads themselves:

```rust
enum Condition<C, D> {
    Local(C),
    ThirdParty(D),
}
```

Instantiating `Macaroon<Condition<Caveat, DischargeRequest>>` would
also require nested payloads: `Local` carries a whole `Caveat`.
[Macaroons][mac] specify an ordered chain and bound
discharges. A signed IdP discharge would be a distinct protocol.
[Modes](MODES.md) decide whether a procedure verifies or issues a
credential. Changing `C` does not decide which inputs are known or
produce a missing discharge.

## Other use cases

| Use case | What the types express | What remains separate |
| --- | --- | --- |
| `Signed<Grant>` | A reusable envelope with a concrete payload. | Authenticated purpose, key selection, and verification. Compare [RFC 8725, sections 3.11 and 3.12][purpose]. |
| `Redactable<T>` and `Disclosure<T>` | A salted original and a later choice of opening or commitment. | Prove the same commitment for a valid opening. A hidden subtree alone cannot establish that all critical fields were understood. |
| `Instant<Clock>`, `Duration<Clock>` | A phantom argument could distinguish Unix seconds from monotonic ticks without storing another value. | Generic scalar wrappers and a shared-clock rule for `within`. [Today's rule](TYPES.md#how-the-frontend-checks-a-predicate) accepts any word as width. |
| `[u8; 16]`, `[u8; 0..=32]` | Exactly 16 bytes versus at most 32. | The [named frontend](GRAMMAR.md#named-policies) checks both forms. General collections need their own traversal bounds. |
| `Signed<T, Scheme>` | Distinguish algorithms and tie key and signature types together. | A choice of algorithm must determine the related types. A signing method also needs the corresponding key and a correctness law. |
| `Capability<R, A>` and C-lists | Describe the resource and allowed operations on a host-issued handle. A closed sum can describe a fixed set of handle types. | The host protects references and resolves them in the right C-list. A decoded record grants no authority. Open-ended collections might later need existential types. |

## Acceptance criteria

- Compile the job pair to the ten bytes above. Reject a mixed pair,
  a bare `Lease`, wrong arity, both invalid requirements independently,
  and a generic entry. Accept two differently typed calls to the same
  helper in one policy and verify that each reads its own slots.
- Exercise the nested path `x.resource.id`, duplicate leaf bindings,
  growing recursive types, and oversized acyclic products. Check
  rejection before allocating the full expansion.
- Keep [ShellGuard](../examples/status.shk) at 72 bytes and 34
  instructions. Compare the [generated Rust](../rust/tests/fixtures/status.rs)
  byte for byte and retain the [independent oracle](AUDIT.md).
- For Proofbuf, compare all three concrete encodings against the generic
  Rust example. Round-trip the values and compare digests. Reject a
  nested message in a scalar slot and a scalar in a message slot.
  Repeat these checks against generated codecs once those exist.
- Keep the [caveat policy](../examples/caveat.shk) at 24 bytes and
  10 instructions. Once nested enums are supported, substitute
  `Caveat` into a generic container, preserve both [example encodings](ENUMS.md#proofbuf-one-field-selects-one-variant),
  and require all arms in any specialized match.

## Prior art and alternatives

**Martín Abadi's** distinction between [what someone says and what a
service accepts](INFLUENCES.md#martín-abadi-who-speaks-and-with-what-authority)
is the reason to let a policy choose its interpretation. John DeTreville's
Binder attributes imported rules to their source. Matt Blaze and his
coauthors' PolicyMaker and KeyNote, and later Biscuit, put the final
trust decision with the authorizer. See
[credentials as policy](INFLUENCES.md#credentials-as-policy).

| Precedent | What to use or leave out |
| --- | --- |
| [Mycroft and O'Keefe][prolog], [TFF1 section 2][tff], and [Mercury][mercury] | Separate a polymorphic declaration from its instances. TFF1 supplies a first-order model with fixed-arity constructors. Infer call arguments instead of spelling out TFF1 terms. |
| [Soufflé][souffle] and [Formulog][formulog] | Catch accidental joins and reuse typed data in logic. Retain exact nominal equality and nonrecursive definitions. |
| [Rust generics][rust], [monomorphization][mono], and [phantom parameters][phantom] | Specialize concrete applications statically. Keep the [type theory](TYPES.md#where-the-lambda-cube-helps) smaller than a general-purpose language. |
| [ASN.1 parameterization][asn], [CDDL section 3.10][cddl], and [Cap'n Proto][cap-generics] | `SIGNED{TBSCertificate}` and generic schema rules are direct precedents. Keep tags and bounds explicit rather than inheriting a memory layout. |
| [Veriform, Serde, nom, and LangSec](INFLUENCES.md#data-and-proof-tools) | Generate codecs from data declarations. Require full recognition before handing values to policy. |
| [Why3 cloning][why], its [queue example][queue], [OCaml functors][ocaml], and [Soufflé components][components] | Supply types and operations together. Why3 also turns cloned axioms into proof obligations by default. Start with named substitutions, not a full module calculus. |
| [Haskell classes][haskell], [Mercury constraints][classes] and [functional dependencies][deps], and [Rust associated types][assoc] | A class can require an operation. A dependency can require one type to determine another. An associated type names that projection. None chooses which interpreter the local policy trusts. |
| [Mark Miller's *Robust Composition*][miller] and [Mercury existentials][exists] | A protected reference table and hiding the type of an entry solve different problems. |
| [Pact and Ivy](INFLUENCES.md#compiling-predicates-for-a-small-machine), [Cryptol, Snarky, F*, and Lean](INFLUENCES.md#data-and-proof-tools) | Resolve calls before execution, separate relations from witnesses, and state proof obligations outside the small VM. |

[header]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf/src/field/header.rs
[vint]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf/src/vint64.rs#L160-L173
[derive]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf_derive/src/message.rs#L138-L200
[cap-generics]: https://capnproto.org/language#generic-types
[brand]: https://github.com/capnproto/capnproto/blob/a375659ea6f8edb55e077b85b3aa0e94dfa573b8/c%2B%2B/src/capnp/schema.capnp#L387-L431
[parser]: ../lean/Shikaku/Surface/Parser.lean
[mac]: https://theory.stanford.edu/~ataly/Papers/macaroons.pdf#page=6
[purpose]: https://www.rfc-editor.org/rfc/rfc8725.html#section-3.11
[prolog]: https://softwarepreservation.computerhistory.org/prolog/lisbon/lpw83/p107-Mycroft.pdf
[tff]: https://www21.in.tum.de/~blanchet/tff1spec.pdf#page=2
[mercury]: https://mercurylang.org/information/doc-latest/mercury_reference_manual/Types.html
[souffle]: https://souffle-lang.github.io/types
[formulog]: https://cs.pomona.edu/~michael/papers/oopsla2020_formulog.pdf#page=8
[rust]: https://doc.rust-lang.org/reference/items/generics.html
[mono]: https://rustc-dev-guide.rust-lang.org/backend/monomorph.html
[phantom]: https://doc.rust-lang.org/std/marker/struct.PhantomData.html
[asn]: https://www.rfc-editor.org/rfc/rfc6025.html#section-2.3
[cddl]: https://www.rfc-editor.org/rfc/rfc8610.html#section-3.10
[why]: https://why3.org/doc/syntaxref.html#module-cloning
[queue]: https://why3.org/stdlib/pqueue.html
[ocaml]: https://ocaml.org/docs/functors#using-an-existing-functor-setmake
[components]: https://souffle-lang.github.io/components
[haskell]: https://www.haskell.org/onlinereport/haskell2010/haskellch4.html
[classes]: https://www.mercurylang.org/information/doc-release/mercury_ref/Type-class-constraints-on-predicates-and-functions.html
[deps]: https://www.mercurylang.org/information/doc-release/mercury_ref/Functional-dependencies.html
[assoc]: https://doc.rust-lang.org/reference/items/associated-items.html#associated-types
[miller]: https://www.erights.org/talks/thesis/index.html
[exists]: https://www.mercurylang.org/information/doc-release/mercury_ref/Existential-types.html
[terms]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/ModelTheory/Syntax.html#FirstOrder.Language.Term
[subst]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/ModelTheory/Syntax.html#FirstOrder.Language.Term.subst
[realize]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/ModelTheory/Semantics.html#FirstOrder.Language.Term.realize_subst
[checker]: https://lean-lang.org/examples/1900-1-1-a-certified-type-checker/
[interp]: https://lean-lang.org/examples/1900-1-1-the-welltyped-interpreter/
[mvcgen]: https://lean-lang.org/doc/tutorials/latest/mvcgen/
