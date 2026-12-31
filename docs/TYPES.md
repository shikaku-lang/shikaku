# Shikaku's type system

Shikaku's type system checks that a policy uses each input in a way
that makes sense for its declared type. Two values can occupy the
same number of bytes and still mean different things.

## What can we check before a request arrives?

Shikaku v0.2 checks types *statically*, while compiling the policy.
Declare separate types for two kinds of identifier and the compiler
will keep them apart. This is *nominal typing*. The virtual machine
(VM) later sees only the underlying identifiers. The host must put
the right value in each input slot.

An entry predicate takes records or enums and checks that all its
requirements hold. Helpers can also take byte arrays and slices.
The language is *first-order*. Predicates can call other predicates
by name, but cannot take them as arguments. Calls cannot be recursive.

A successful evaluation produces a Boolean. A malformed program,
a missing input, and an insufficient budget are errors, distinct
from a false result.

New to predicates? [Trace the job comparison](TUTORIAL.md#find-the-value-behind-a-name)
first. The [grammar](GRAMMAR.md) gives the complete rules. Below we
follow a comparison from source to bytes, then try
[matching an enum](#matching-an-enum) and
[checking two leases](#parameterized-data-and-predicates).
For the proof, see [how a comparison becomes a proposition](LEAN.md#read-a-policy-as-a-proposition).

## Two identifiers, two jobs for the type checker

In [ShellGuard](../examples/status.shk), jobs and time windows both
have 16-byte identifiers. First, prevent comparing a job with a window.
Second, ensure the VM compares two identifiers rather than interpreting
either as an integer. Different parts of the compiler handle these jobs.

Here is a complete policy that checks only the job. The window is present
so we can try the wrong comparison.

```text
struct JobId(id);
struct WindowId(id);

struct Grant {
    job: JobId,
    window: WindowId,
}

struct Request {
    job: JobId,
}

predicate matches(g: Grant, q: Request) {
    require q.job == g.job;
}

entry matches {
    q.job = id:0;
    g.job = id:1;
    g.window = id:2;
}
```

Save the block as `job.shk` at the repository root. From `lean/`:

```sh
lake build
lake env lean --run Main.lean compile ../job.shk ../job.shkc
lake env lean --run Main.lean inspect ../job.shkc
```

The compiler checks the field types, then emits the three instructions
of `(eq.id id:0 id:1)`. The header and instructions in hex are:

```text
53 48 4b 01 03 00 03 01 09 00
```

Change just `g.job` in the requirement to `g.window`. This *source*
must fail with `cannot compare JobId and WindowId`. Changing the second
load in the *bytecode* from `03 01` to `03 02` would still pass VM
validation: both are identifier loads. A host that accepts arbitrary
bytecode must decide which facts to expose. Validation cannot recover
the author's names or establish the intended policy.

## Source types and representations

A **nominal** type is identified by its declaration. A **sort** is one
of the three kinds of values that the core and the VM distinguish.
Several different source types can erase to one sort.

| Field or payload type | Core sort | Host value in Rust | Lean model |
| --- | --- | --- | --- |
| `bool` | `flag` | `bool` | `Bool` |
| `uint<N>` or a named wrapper such as `struct T(uint<4>);` | `word` | `u64` | `Nat` in the core |
| `id` or `struct T(id);` | `ident` (table `id`) | `[u8; 16]` | A list of exactly 16 bytes |

`JobId` and `WindowId` are distinct types, not aliases of `id`.
Neither converts implicitly to `id`. A named scalar wraps only a plain
unsigned integer or `id`, never another wrapper. It has no constructor
at runtime. Its name says nothing about the origin of the value.

A record is a named product. Its fields may be scalars, other records,
or type parameters. Once all arguments are supplied, the leaves are
scalars. An enum is a named sum of variants, each carrying either no
data or one scalar. Enums can be whole predicate parameters, but cannot
appear in fields or type arguments. Distinct declarations or different
generic arguments give distinct types even when their layouts agree.
There are no casts or user-defined subtyping rules.

The Lean model uses natural numbers to state word properties without
overflow. Every host word embeds in this model. In particular, the upper
bound of `within` is a mathematical sum. See the [arithmetic argument](DESIGN.md#from-an-expression-to-bytes)
for why the host can use a guarded subtraction instead.

### Widths and aliases

In the [narrow quota](../examples/narrow.shk), two four-bit counters
share the same unit as a five-bit limit:

```rust
struct Quota {
    used: uint<4>,
    request: uint<4>,
    limit: uint<5>,
}
```

The width in `uint<N>` is a count of bits, from 1 through 64. The
`2^N` possible values start at zero, so the maximum is `2^N - 1`.
The [Lean model](../lean/Shikaku/Widths.lean) uses `Fin (2 ^ N)`
to express that bound. `u8`, `u16`, `u32`, and `u64` name exactly
`uint<8>`, `uint<16>`, `uint<32>`, and `uint<64>`. For other widths,
use angle brackets as in `uint<13>`. There is no built-in `u13`.

The name `u` is available for user declarations. If a declaration,
generic parameter, or arm binder uses `uint`, `u8`, `u16`, `u32`, or
`u64`, rename it. Field names can keep those spellings.

A host still supplies the full `u64` values. The compiler emits a
[range check](ARITHMETIC.md#narrow-inputs) for each narrow slot.
Putting 16 in `q.used` denies even if the mathematical sum fits
the limit. A decoder that discards the high bit would turn 16 into
zero before the check. Reject malformed documents before binding
facts, and never truncate an input to make it fit.

Two plain integers of different widths can be compared directly.
Every four-bit value is also a five-bit value, so comparing `q.used`
with `q.limit` loses no information. This rule does not make the
types equal. A nominal declaration such as `struct Tick(uint<4>);`
still requires another `Tick` or a fitting literal for a comparison.
Even `uint<1>` is an integer: it cannot replace a flag.

[RFC 0002](../rfcs/0002-byte-inputs.md) uses the same constant
parameters for a different unit. In `[u8; 0..=N]`, the 8 is
the width of an element in bits. `N` bounds the number of **bytes**.
Two fields with the same bound can have different actual lengths.
The [named frontend](GRAMMAR.md#named-policies) checks byte types
and bindings. The compiler preserves the contract of every byte slot.
A byte field cannot stand in for an `id`, even when both are 16 bytes.
Only `bytes_equal` compares byte fields; `len` produces a plain `u64`.

## Binary patterns

The [frame](../examples/frame.shk) checks the two markers before
reading a single field from the enclosed record.

```rust
    let [1, record @ .., 255] = f.wire;
```

A name in place of `1` would bind a `u8`. Writing `first: [u8; 1]`
there would instead borrow one byte. Only the integer can participate
in a sum. Only the view can serve as the input to another pattern.
The middle `record` borrows all bytes left over. Removing two bytes
from `[u8; 0..=259]` leaves `[u8; 0..=257]`. Starting with an exact
`[u8; 259]` would give an exact `[u8; 257]`.

```rust
    let bits [2: uint<4>, count: u8, kind: uint<4>, body @ ..] = record;
```

The widths reserve two bytes. Extraction ensures that `kind` fits
four bits. The compiler rejects a comparison with 16, just as it
would for a four-bit input. The eight-bit `count` can be compared
with the plain `u64` returned by `len(body)` without truncation.

A helper can take a view directly. In [`add_one`](../examples/framed-add.shk),
`bits` names its parameter and also introduces a bit pattern. The
parser recognizes the keyword only in `let bits [`. Resolve the input
before introducing the pattern's names. No new binding may hide a
live one.

For a generic input of `[u8; N]`, a span of `[u8; N]` always fits,
including at zero. A single byte followed by a rest requires N to
be at least one. The [generic checker](../lean/Shikaku/Surface/Binary.lean)
considers all legal substitutions, even when every caller happens to
supply a nonempty view. See the [layout rules](GRAMMAR.md#binary-patterns)
and [worked example](BINARY.md).

## How the frontend checks a predicate

The [parser](../lean/Shikaku/Surface/Parser.lean) collects declarations
before the [schema checker](../lean/Shikaku/Surface/Schema.lean) resolves
type names, checks calls and field paths, and enumerates the entry's
scalar leaves. Forward references are allowed. The [frontend](../lean/Shikaku/Surface.lean)
combines four kinds of information for the example above:

| Information | Example |
| --- | --- |
| Type declarations | `Grant.job : JobId`; `JobId` uses the `id` table |
| Predicate signatures | `matches(Grant, Request)` is a proposition |
| Current parameter scope | `q` names the entry's `Request` argument |
| Entry layout | `q.job` reads `id:0` |

To type `q.job`, look up `q` in the current scope, find its record
declaration, and select the field named `job`. The result has type
`JobId`. Repeat for `g.job`. Only after establishing that the two
types agree can the compiler use their common representation to select
the equality opcode.

Every named requirement must yield a Boolean. In the following table,
`x`, `y`, and `z` stand for field paths or scalar payload binders.
The letters `a` and `b` in a call stand for whole parameters.

| Requirement | Condition for acceptance | Lowering |
| --- | --- | --- |
| `x` | Operand has type `bool` | Flag load |
| `p(a, b)` | Arity and each positional record or enum type match | Expand the body in a fresh scope |
| `match a { ... }` | Every variant of the enum has exactly one Boolean arm | Combine the arms using selector tests |
| `!x`, `!p(a, b)`, or `!match a { ... }` | Boolean operand, predicate call, or complete match | Negate that subtree |
| `x == y`, `x != y` | Two plain integers, two words of the same nominal type, or two identifiers of the same type | Equality, optionally followed by negation |
| `x < y`, `x <= y` | Two plain integers or two words of the same nominal type | Unsigned comparison |
| `x <= y < z` | Both order comparisons are legal | Conjoin the two comparisons, loading `y` twice |
| `x + y <= z`, `z < x + y`, and other [sum comparisons](GRAMMAR.md#inputs-and-evaluation) | Plain integers of any widths; any term may be a word literal | Compare the exact sum with `z`, optionally negating the result |
| `contains_bits(x, y)`, `intersects_bits(x, y)` | Plain integers of equal width; a literal must fit its partner | Test containment or overlap, optionally followed by `!` negation |
| `within(x, y, z)` | Same word type for `x` and `z`; any word type for `y` | Test `x <= z < x + y` |

Here "word type" includes every plain integer and its nominal wrappers.
Comparing a `Tick` to a `Timestamp` fails, but two `Principal` values
can be ordered if both wrap `u64`. Even a
`Principal` could be used as the width in `within`. The host and policy
author still have to agree on units. A future unit system would need
more than the names of the wrappers.

Alternatives in `require r.clear || r.enrolled;` must each be Boolean.
Every alternative is evaluated. Use multiple requirements for conjunction.

In `require 0 < r.start;` the literal must fit the word type of `r.start`.
A binary comparison can take one literal on either side. The narrow
quota would reject `require q.used < 16;` because 16 cannot inhabit
`uint<4>`. A literal duration in `within(r.start, 61, r.now)` uses
the units of the endpoints but has its own `u64` range.
Decimal constants can be at most 18446744073709551615 and take
no host slots. The parser rejects larger values before converting
to `UInt64`. Both `255` and `256` cost one instruction, although the
latter takes [eight more bytes](GRAMMAR.md#bytecode).
Slot indices still fit in one byte.

Try replacing the requirement in the [quota policy](../examples/quota.shk)
with either of these tests for at least one remaining byte:

```rust
require q.used + 1 <= q.limit;
require q.used < q.limit;
```

For plain `u64` fields these tests agree, even when `q.used` is the
largest possible word. The first compares the [mathematical sum](ARITHMETIC.md)
with the limit. It never needs a word to hold that sum. Change both
fields to a nominal `Principal` and only the second test type checks:
ordering two principals does not imply that adding one to a principal
makes sense.

A sum comparison accepts plain integers of different widths. It
has no result width to constrain its literals: `q.used + 1 <= 16`
is legal even for the four-bit counter. Even `1 + 2 == 3` is well
typed. A plain unsigned payload binder can supply any term inside its
own arm. Neither a nominal payload nor an arbitrary type parameter
satisfies that requirement.

Bit tests also exclude nominal words. The [upload policy](../examples/upload.shk)
checks two permission sets:

```rust
require contains_bits(r.granted, r.requested);
require !intersects_bits(r.requested, 12);
```

Both fields are plain `u64`. The first test asks whether every requested
bit is granted. The second vetoes a request containing bit 2 or 3
because 12 = 4 + 8. The `!` negates a Boolean; it does not invert the
bits of either word. With a grant of 7 and a request of 5, containment
holds, but the veto applies because bit 2 is set. Changing the grant's
type to `Principal` would fail before lowering even if it used the same
word slot. A bit test cannot return a word to another test.

Changing both fields to `uint<3>` makes the second test ill typed:
the mask 12 needs four bits. Accepting only its low bits would silently
change the policy. Two word literals in a bit test use `u64`.

The [core grammar](GRAMMAR.md#core-expressions) also permits Boolean
literals and word literals in arbitrary word positions. It has no nominal
field types. Neither syntax converts a number to a Boolean or supports
equality on whole records or enums.

## Matching an enum

In the [caveat policy](../examples/caveat.shk), one restriction depends
on the request method and the other on a timestamp:

```rust
enum Caveat {
    ReadOnly,
    ExpiresAt(Timestamp),
}
```

The declaration fixes the cases and their payload types. The policy
decides what each case means:

```rust
predicate satisfied(c: Caveat, r: Request) {
    require match c {
        Caveat::ReadOnly => r.is_read,
        Caveat::ExpiresAt(deadline) => r.now < deadline,
    };
}
```

First check that the patterns belong to `Caveat`. Their names must be
a permutation of the variant names: adding a new variant forces both
this match and the [entry binding](GRAMMAR.md#enum-bindings) to change.
The [coverage checker](../lean/Shikaku/Surface/Coverage.lean) sees the
original list before looking up any arm, so a duplicate cannot overwrite
a previous test.

Next, check each arm in its own scope. The first arm needs no binder:
`r.is_read` already has type `bool`. The second binds `deadline` with
type `Timestamp`, so the comparison with `r.now` is legal. A distinct
`Duration` would fail that comparison even if it also wrapped `u64`.
The first arm cannot read `deadline`, and neither arm can read
`c.ExpiresAt` directly. Otherwise the policy could observe a payload
that does not exist for the supplied case.

Finally, erase the names. The entry's `flag:0` selects `ReadOnly` when
true and `ExpiresAt` when false. Conjoin each case test with its answer,
then take their disjunction:

```text
(or (and flag:0 flag:1)
    (and (not flag:0) (lt word:0 word:1)))
```

Only the selected arm can contribute a true answer. Both arms still run:
even a read restriction needs both word slots. Five loads and five
operators cost 10 instructions. With enough budget and complete inputs,
[`select_padding`](../lean/Shikaku/Surface/Selector.lean)
proves that the emitted match keeps its result when the selected case and
its answer stay fixed. With missing inputs, the Rust VM can return an
error. [The enum guide](ENUMS.md) works through the distinction.
If an inactive payload has a narrow integer type, its slot must
also pass the entry's range check. Use public zero padding.

## Calls, layout, and erasure

An entry assigns distinct slots to scalar leaves, enum selectors, and
each variant payload. A slot is a table and an index from 0 through 255.
The tables are disjoint, so `word:0` and `id:0` can coexist. The job example binds
`id:2` even though no instruction reads it. The resulting Rust program
requires only the first two identifiers.

An unused narrow field differs from an unused ID. Its range check
loads the slot even if the body never refers to it. Expanding several
calls that use the same entry field still requires just one check.

In the full status policy, the call `matches(grant, request, facts)`
binds the helper's `g`, `q`, and `t` to those arguments, respectively.
A call can pass the same argument twice. It cannot capture another
parameter by looking up its spelling in the caller. Each helper expands
to one subtree, with the original entry bindings preserved.

Every block is nonempty. Three requirements `a`, `b`, and `c` become
`(and a (and b c))`. Their grouping affects stack depth and the emitted
bytes. Both operands are evaluated, so a missing input can cause an
error even when the other operand is false.

A well-typed body is not enough for admission. All predicates must be
reachable from the entry, the call graph must be acyclic, and expansion
must fit the [machine limits](GRAMMAR.md#validation-and-budget). First-order
syntax by itself gives no such bound.

## What Lean and Rust can enforce

In [Core.lean](../lean/Shikaku/Core.lean), the result sort is an index
of the expression type. Here are the relevant constructor signatures,
written without their argument names:

```lean
Expr.ident  : UInt8 → Expr .ident
Expr.lit    : UInt64 → Expr .word
Expr.eqId   : Expr .ident → Expr .ident → Expr .flag
Expr.lt     : Expr .word → Expr .word → Expr .flag
Expr.sumCmp : SumCmp → Expr .word → Expr .word → Expr .word → Expr .flag
Expr.bits   : BitTest → Expr .word → Expr .word → Expr .flag
```

A Lean term using `Expr.lt` cannot take an `Expr .ident` as its second
operand. A sum comparison returns an `Expr .flag`, so it cannot supply
a word to another comparison. The two identifiers in `Expr.eqId`, however,
have lost their source names. The [checked interface](../lean/Shikaku/Surface/Plan.lean)
keeps them alongside the expression. It records the concrete entry
parameters, each leaf's path, nominal type, storage type, and slot,
and each selector's variant order. Even an unread field remains part
of the interface. [Rust bindings](THREE-WAYS.md#generate-typed-rust-bindings)
use it to distinguish `JobId` from `WindowId` before packing the tables.

Lean uses dependent types to represent expression sorts. In Shikaku, a width may
depend on a compile-time constant, never on an arbitrary expression or
a fact read at runtime.

A future Rust frontend could use three expression enums. The Boolean
enum's `LessThan` variant would take two word expressions, and its
`EqualId` variant two identifier expressions. It would still need to
check nominal types before constructing those nodes. The current
[Rust interpreter](../rust/src/lib.rs) never builds a source tree.
It checks stack sorts on borrowed bytecode and accepts only a final
stack containing exactly one Boolean.

[Surface.conjoin_iff](../lean/Shikaku/Surface.lean) proves the meaning of
a block given its typed requirements. [compileSource_correct](../lean/Shikaku/Frontend.lean)
connects successful compilation to execution of the parsed tree on
total facts with enough budget. Neither proves that name resolution
implements this guide. [Check.lean](../lean/Check.lean) tests binding,
rejection, and agreement with the independently specified status bytes.
See the [audit guide](AUDIT.md) for the exact proof boundaries.

## Parameterized data and predicates

The [lease example](../examples/lease.shk) compares two deadlines.
Why should it matter what the resources are if the VM never reads them?

### Parameterized data

```rust
struct Lease<T> {
    resource: T,
    until: Timestamp,
}
```

`Lease` takes one type argument. In the language of kinds, its shape
is `Type -> Type`, whereas `Lease<JobId>` has kind `Type`. A field
can have type `Lease<JobId>` but not bare `Lease`. Substituting `JobId`
for `T` makes `resource` an identifier. Substituting a record `Job`
with an `id` field instead gives the deeper path `x.resource.id`.
Only a scalar leaf gets a slot.

The compiler checks every record declaration for cycles before
expanding fields. Rejecting only repeated concrete types would miss
this invalid declaration:

```text
struct Bad<T> { next: Bad<Lease<T>> }
```

Starting from `Bad<JobId>`, each expansion grows the argument. The
declaration graph catches the edge from `Bad` back to itself. This
still allows finite uses such as `Lease<Lease<JobId>>`. The compiler
also [bounds expansion](GRAMMAR.md#generic-declarations): an acyclic
record can double the number of leaves at each level.

### Rank-1 polymorphism

Our predicate requires the same resource type in both arguments:

```rust
predicate expires_no_later<T>(a: Lease<T>, b: Lease<T>) {
    require a.until <= b.until;
}

predicate check(x: Lease<JobId>, y: Lease<JobId>) {
    require expires_no_later(x, y);
}
```

Read the signature as "for every permitted T, a predicate on two
leases of T." The quantifier belongs to the outer declaration. Inside
the body, `T` is fixed but arbitrary. Both deadlines are timestamps
regardless of `T`. Comparing `a.resource == b.resource` would fail:
an arbitrary `T` need not support equality, even if all callers happen
to supply identifiers.

At the call, the first argument fixes the helper's `T` to `JobId`.
Change just `y` to `Lease<WindowId>` and the second argument conflicts.
The [inference theorems](../lean/Shikaku/Surface/Infer.lean) show that
on success every declared type parameter has a binding and substituting
those bindings into the signature gives the actual types in order.
[`Record.project_subst`](../lean/Shikaku/Surface/Project.lean) shows
why a well-scoped field with the right number of record arguments has
the same type whether we substitute into those arguments before or
after projecting the field.

With the original bindings, the entire policy becomes
`(le word:0 word:1)`. [`Lease.checked`](../lean/Shikaku/Lease.lean)
proves the decision for those ten bytes. [The compiler tests](../lean/Check.lean)
connect the file to that literal and exercise rejection before erasure.

A future Proofbuf schema language could reuse the data declarations
without supporting predicates. It would still need separate rules
for field numbers, bounds, critical fields, and the representation
covered by a signature. See [Generics and parametric polymorphism](GENERICS.md)
for example encodings and the distinction between recognizing a signed
payload and authenticating it.

### Where the Lambda Cube helps

[Barendregt, Lambda Calculi with Types, section 5.1](https://people.mpi-sws.org/~dreyer/tor/papers/barendregt.pdf#page=78)
classifies calculi by the abstractions they support. Shikaku is not a
vertex of the cube. Its first-order predicates can be modeled by simply
typed functions over products and sums, but the language has no lambda
abstraction, function-valued fields, or partial application.

| Design choice | Relation to the cube |
| --- | --- |
| Declare and apply `Lease<T>` | A fixed-arity type constructor. No general type-level functions are needed. |
| Check `expires_no_later<T>` for every `T` | Terms abstract over types, the direction of System F. Rank-1 signatures are a restriction. |
| Declare `Sample<const N: nat>` with a field of type `uint<N>` | A type can depend on a [restricted natural index](GENERICS.md#constant-parameters). |
| Abstract over a constructor `F` and form `F<T>` | Higher-kinded abstraction, going beyond parameters of kind `Type`. |
| Let a type depend on an arbitrary term in scope | The dependent-type direction. The current Lean implementation uses it; the policy language does not. |

Shikaku implements the first three choices. They do not require
passing a predicate as a value or enumerating types at runtime. They
also say nothing about whether an argument is supplied or produced.
That is a separate question for [modes](MODES.md). For examples of
other choices, see [logic programming, types, and modes](INFLUENCES.md#logic-programming-types-and-modes).
