# Shikaku v0.2

For a first program, [walk through a retry](TUTORIAL.md). To find
the implementation of a rule, use the [source map](README.md#follow-the-code).

This document specifies the text accepted by the reference compiler and
the bytes accepted by the interpreter. The language is a quantifier-free,
many-sorted fragment of first-order logic. Its only free variables are
the indexed facts. Two input syntaxes share the same typed core and
bytecode. The named syntax is experimental. See the [type system](TYPES.md)
for a worked example of type checking and erasure.

The language and [bytecode](#bytecode) share the major and minor
versions of the [`shikaku` crate](../rust/Cargo.toml). **Shikaku v0.2
is in development.** This document describes `0.2.0-pre`. Breaking changes
are still possible. The compiler reads `status.shk` and writes `status.shkc`.
The interpreter checks the header, not the filename.

## Text

A source is at most 65,536 bytes of UTF-8, including comments. ASCII space,
tab, CR, and LF separate tokens. Names are case-sensitive. After leading
whitespace, `struct`, `enum`, `predicate`, `entry`, or `//` selects the named
parser. Other files use the core parser. A parse error never switches grammars.
In the EBNF below, square brackets indicate optional text and braces
indicate repetition.

### Named policies

A module declares the shapes of the host inputs, the rules on those
inputs, and one mapping to the VM tables. For example:

```rust
struct Sample { now: u64, deadline: u64 }

predicate active(s: Sample) {
    require s.now < s.deadline;
}

entry active {
    s.now = word:0;
    s.deadline = word:1;
}
```

This emits the bytes of `(lt word:0 word:1)`. The names never appear in
the bytecode. See [ShellGuard](../examples/status.shk) for multiple
records, nominal types, and predicate calls. The
[caveat policy](../examples/caveat.shk) checks one of two restrictions:

```rust
predicate satisfied(c: Caveat, r: Request) {
    require match c {
        Caveat::ReadOnly => r.is_read,
        Caveat::ExpiresAt(deadline) => r.now < deadline,
    };
}
```

`ReadOnly` carries no data. The other arm binds `deadline` to the timestamp
inside `ExpiresAt`. The [entry](#enum-bindings) tells the compiler which
slots to read.

The [lease policy](../examples/lease.shk) requires the resources of two
leases to have the same type:

```rust
struct Lease<T> {
    resource: T,
    until: Timestamp,
}

predicate expires_no_later<T>(a: Lease<T>, b: Lease<T>) {
    require a.until <= b.until;
}
```

The two declarations introduce separate type parameters. The predicate
uses its own `T` twice. [Call checking](#generic-declarations) enforces
that agreement before the compiler discards the unused resources.

The [quota policy](../examples/quota.shk) compares an exact sum to a
limit without asking for a word to hold the sum:

```rust
predicate fits(q: Quota) {
    require q.used + q.request <= q.limit;
}
```

The opposite question, whether the request would exceed the limit, is
`q.limit < q.used + q.request`. Both comparisons have a Boolean answer
even when the exact sum needs 65 bits.

The [narrow quota](../examples/narrow.shk) uses the same predicate with
smaller input ranges:

```rust
struct Quota {
    used: uint<4>,
    request: uint<4>,
    limit: uint<5>,
}
```

Each counter can hold 15. Their sum can reach 30, so the five-bit limit
can cover every possible request. The [range checks](ARITHMETIC.md#narrow-inputs)
are part of the decision even if the predicate is negated.

The [upload policy](../examples/upload.shk) checks that a request
uses at least one bit, uses only granted bits, excludes two specific
bits, and fits a size limit:

```rust
require r.requested != 0;
require contains_bits(r.granted, r.requested);
require !intersects_bits(r.requested, 12);
require r.bytes <= 4096;
```

The mask 12 selects bits 2 and 3, counting from bit 0 at the low end:
12 = 4 + 8. Even if both are granted, requesting either one fails
the third requirement. The size limit is part of the policy, so the
host supplies only the actual byte count.

The [fingerprint](../examples/fingerprint.shk) and
[upload window](../examples/upload-window.shk) examples use
[RFC 0002](../rfcs/0002-byte-inputs.md) byte inputs. Run these commands
from `lean/` after `lake build`.

~~~sh
lake env lean --run Main.lean check ../examples/fingerprint.shk
lake env lean --run Main.lean compile ../examples/fingerprint.shk .lake/fingerprint.shkc
lake env lean --run Main.lean inspect .lake/fingerprint.shkc
lake env lean --run Main.lean compile ../examples/upload-window.shk .lake/upload-window.shkc
lake env lean --run Main.lean inspect .lake/upload-window.shkc
~~~

`check` validates named declarations, calls, and bindings. Use `compile`
to assemble the program and `inspect` to check the resulting bytes.
Any declared byte input, even one the predicate never reads, requires
[byte contracts](#byte-contracts). The [frame policy](../examples/frame.shk)
also [destructures](#binary-patterns) its input. It checks the two
markers with `let [1, record @ .., 255] = f.wire;` and reads three
integer fields from the first two bytes of `record`.

```rust
let bits [2: uint<4>, count: u8, kind: uint<4>, body @ ..] = record;
```

```ebnf
module      = { record | scalar | enumeration | predicate | entry }, EOF ;
record      = "struct", name, [ typeParams ], "{", namedList, "}" ;
scalar      = "struct", name, "(", typeExpr, ")", ";" ;
enumeration = "enum", name, "{", variant, { ",", variant }, [ "," ], "}" ;
variant     = name, [ "(", typeExpr, ")" ] ;
typeParams  = "<", typeParam, { ",", typeParam }, [ "," ], ">" ;
typeParam   = name | "const", name, ":", "nat" ;
typeExpr    = byteType | name, [ "<", argument, { ",", argument }, [ "," ], ">" ] ;
byteType    = "[", octet, ";", [ "0", "..=" ], (literal | name), "]" ;
octet       = "u8" | "uint", "<", "8", ">" ;
argument    = typeExpr | literal ;
namedList   = named, { ",", named }, [ "," ] ;
named       = name, ":", typeExpr ;
predicate   = "predicate", name, [ typeParams ], "(", namedList, ")", "{",
              { bindingStmt }, requirement, { requirement }, "}" ;
bindingStmt = "let", [ "bits" ], "[", [ item, { ",", item }, [ "," ] ], "]",
              "=", operand, ";" ;
item        = ".." | name, "@", ".."
            | (name | literal), [ ":", unsigned ]
            | name, ":", "[", octet, ";", (literal | name), "]" ;
unsigned    = "uint", "<", (literal | name), [ "," ], ">" | "u8" | "u16" | "u32" | "u64" ;
requirement = "require", (condition, { "||", condition } | [ "!" ], matchExpr), ";" ;
matchExpr   = "match", name, "{", arm, { ",", arm }, [ "," ], "}" ;
arm         = name, "::", name, [ "(", name, ")" ], "=>", condition ;
condition   = [ "!" ], (operand | call | bitTest | byteTest)
            | (operand | length), comparison, term
            | literal, comparison, (operand | length)
            | operand, "<=", operand, "<", operand
            | sum, comparison, term
            | term, comparison, sum
            | "within", "(", operand, ",", scalarTerm, ",", operand, ")" ;
comparison  = "==" | "!=" | "<" | "<=" ;
sum         = term, "+", term ;
bitTest     = ("contains_bits" | "intersects_bits"), "(", scalarTerm, ",", scalarTerm, [ "," ], ")" ;
byteTest    = "bytes_equal", "(", operand, ",", operand, [ "," ], ")" ;
length      = "len", "(", operand, [ "," ], ")" ;
term        = scalarTerm | length ;
scalarTerm  = operand | literal ;
operand     = field | name ;
call        = name, "(", operand, { ",", operand }, [ "," ], ")" ;
field       = name, ".", name, { ".", name } ;
entry       = "entry", name, "{", binding, { binding }, "}" ;
binding     = field, "=", ("flag" | "word" | "id" | "bytes"), ":", byte, ";"
            | name, "=", ("flag" | "word"), ":", byte,
              "[", name, { ",", name }, [ "," ], "]", ";" ;
```

`//` comments run to CR, LF, or EOF. Semicolons terminate statements.
Read ASCII names maximally: a letter or underscore, then letters, digits,
or underscores, up to 64 bytes total. Reserve `struct`, `predicate`,
`require`, `entry`, and `within`. The words `enum` and `match` are contextual:
`enum` introduces a declaration and `match` followed by a parameter name
introduces a match. A field `enum.match` and a call `match(r)` remain
valid. Recognize `let [` and `let bits [` at the start of a binding.
Elsewhere `let` and `bits` remain names. The names `contains_bits` and
`intersects_bits` denote bit tests when an argument is a word or a
decimal literal. Calls on whole records still name user predicates.
Recognize `const` and `nat` contextually in a constant parameter
declaration. The enclosing declaration determines whether an argument
name denotes a type or a natural number.
Punctuation separates tokens. Both characters of a two-character
operator, including `::` and `=>`, must be adjacent. In a type expression,
`>>` closes two nested applications. In a requirement, `<` still means
strict ordering. The decimal rules for `byte` and `literal` are
[shared with the core](#core-expressions).

- Declarations may appear in any order. Record, scalar, enum, and predicate
  names share a namespace with the built-in types. Field names are
  unique in a record, as are parameter names in a predicate.
- Fields may contain scalars, byte types, records, or type parameters. Record declarations
  cannot depend on themselves, even indirectly or with changed type arguments.
  Scalars are `bool`, unsigned integers, `id`, and named wrappers.
  A declaration like `struct JobId(id);` gives the representation a
  distinct type. A wrapper's representation must be `id` or a plain
  unsigned integer with a concrete width.
- `uint<N>` holds the integers from 0 through `2^N - 1`. A width is a
  decimal literal from 1 through 64 or a [constant parameter](#generic-declarations).
  The built-ins `u8`, `u16`, `u32`, and `u64` are aliases for `uint<8>`,
  `uint<16>`, `uint<32>`, and `uint<64>`. Only these four abbreviations
  exist. Neither `uint<1>` nor any other integer is a Boolean.
- `[u8; N]` requires exactly N bytes. `[u8; 0..=N]` accepts zero
  through N bytes. Write `..=` without spaces inside the token. Each
  form counts as one leaf. A bound is a decimal word or a constant
  parameter. Neither byte form is a wrapper representation, an enum
  payload, an identifier, or a Boolean.
- Use `bytes_equal(a.x, b.y)` for whole-sequence equality across
  any two byte views. Use `len(a.x)` for the actual length as a
  plain `u64` on either side of a comparison or in any sum position.
  Lengths cannot occur in chains, bit tests, or `within`. Reserve
  these two signatures on views. A predicate like `len(a)` with a
  record parameter remains legal.
- Compare two plain unsigned integers of any widths by value. Named
  words require the same wrapper, even when the widths match.
  Identifiers of the same type support only `==` and `!=`.
- A scalar operand names a field, a bound integer, or an arm payload.
  Used alone or with `!`, the operand must be Boolean. The chain
  `a <= b < c` means `(a <= b) and (b < c)`. Both comparisons must
  be legal.
  In `within(start, width, now)`, the endpoints must have the same word
  type. The width may be any word type. The host must supply the
  correct units; the compiler does not infer units from type names.
- A binary comparison may use a decimal word literal on either side
  of a word operand. The literal must fit that operand's width,
  including the representation of a named word. A window duration
  may be any word literal. Neither needs a host slot. Window endpoints
  and all operands of a chain remain paths.
- A sum comparison has exactly one `+`, on either side of `==`, `!=`,
  `<`, or `<=`. Each term can be a plain unsigned field, a bound integer,
  a plain unsigned arm payload, a length, or a decimal word literal.
  Widths may differ. Even three `u64` literals are legal here. Nominal
  words are excluded. A sum cannot stand alone, appear in a chain, or
  supply another sum or a window argument. The complete comparison can
  appear in a requirement, alternative, or match arm. To apply `!`, put
  the comparison in a predicate and negate the call.
- A bit test takes two plain unsigned terms of equal width. A single
  literal must fit its partner; two literals use `u64`. Its Boolean
  result can be negated directly with `!`.
- A requirement such as `require a.ok || !b.ok || check(c);` succeeds
  if any alternative holds. Each `!` binds only to its flag, call, bit test, or byte test.
  Group alternatives to the right and evaluate every branch in source
  order. A match is a whole requirement. Use a helper predicate to
  include a match or several requirements in one alternative.
- Entry parameters have record or enum types. Calls pass whole parameters
  by position, with matching nominal types. A helper can also take a
  byte field, byte parameter, or borrowed view. Its exact or bounded
  type must match the parameter's. Predicates cannot capture caller names.
  A module has at most 32 predicates, all reachable from the single
  entry predicate, and no direct or indirect recursion.
- Bind every byte leaf to its own `bytes:i` slot, including unused
  leaves. This separate table has indices 0 through 255. Check all
  declared lengths [before the first instruction](#validation-and-budget).
- Bind every scalar leaf, enum selector, and payload exactly once at
  the entry. Use distinct slots within each table: `flag` for Booleans, `word` for
  unsigned words, and `id` for identifiers. Bindings are explicit even
  for unused inputs. Only loads affect the scalar table requirements.
  Every host word narrower than 64 bits gets a load and an upper-bound
  check, including unused fields and inactive payloads. After all
  selector checks, conjoin these checks with the result in ascending
  word-slot order. With complete tables and enough budget, a word
  outside its range denies. A missing loaded slot remains an evaluation error.
- A nonempty block means all its requirements must hold. For three
  requirements the tree is `(and a (and b c))`. A call expands to one
  subtree. Declaration order does not affect the result; changing
  clause order or grouping can change the bytes and peak stack depth.

### Binary patterns

In `01 20 24 00 91 FF`, the [frame](../examples/frame.shk) binds
`record` to `20 24 00 91`. Read each fixed end in increasing address
order, from bit 7 through bit 0 of each byte. The first bit of an
integer is its most significant. After the high four bits of `20`,
the next eight bits join the low four of `20` to the high four of
`24`. Thus `count` is 2, `kind` is 4, and `body` is `00 91`.

- Resolve the right side as a byte field, helper parameter, or earlier
  borrowed view. Introduce the new names together for the rest of this
  predicate. Reject duplicates and shadowing of parameters or locals.
  In a capture position `_` discards the value and can repeat.
- A slice pattern gives each integer one byte. An explicit type must
  be `u8` or `uint<8>`. In a bit pattern every integer needs an explicit
  unsigned type. At width W, bind a plain `uint<W>`, discard W bits,
  or match a decimal literal less than `2^W`.
- Either form can borrow `part: [u8; K]` or skip `_: [u8; K]` at a byte
  boundary. Even a one-byte span remains a view. Widths and lengths
  come from literals or constant parameters, never decoded values.
- At most one rest can separate a fixed prefix and suffix. Borrow it
  with `name @ ..` or discard it with `..` or `_ @ ..`. Each end must
  occupy whole bytes independently. Without a rest the entire pattern
  is the prefix. Thus `[]` recognizes only an empty view and `[..]`
  recognizes every admitted view.

Let P and S count prefix and suffix bytes. For an input of exact or
maximum length N, require `P + S <= N`. With an exact input and no rest,
require equality. A named rest keeps the input's exact or bounded
form with length parameter `N - P - S`. In the frame, the 259-byte
limit becomes 257 for `record` and 255 for `body`. Check all these
rules for every legal generic substitution. For example, `[x, ..]`
cannot cover `[u8; N]` when N can be zero.

The [AArch64 helper](../examples/framed-add.shk) takes the borrowed
view as a parameter named `bits`. It can read only that view, even
when the next byte of the original input would complete an instruction.
See [Destructuring binary data](BINARY.md) and [RFC 0004](../rfcs/0004-binary-patterns.md).

### Generic declarations

In the [lease policy](../examples/lease.shk), the entry predicate
supplies concrete types. Its call supplies only value arguments:

```rust
predicate check(x: Lease<JobId>, y: Lease<JobId>) {
    require expires_no_later(x, y);
}
```

Matching `Lease<T>` against `Lease<JobId>` fixes `T` to `JobId`. The
second argument must agree. Replacing only `y`'s type with
`Lease<WindowId>` is an error even though both ID types use the same
table. Another call may infer a different type independently.

In the [counter policy](../examples/counter.shk), the same rule fixes
a number instead of a type:

```rust
struct Sample<const N: nat> { count: uint<N> }

predicate advanced<const N: nat>(before: Sample<N>, after: Sample<N>) {
    require before.count < after.count;
}
```

Calling `advanced` with two `Sample<8>` records fixes `N` to 8. A
`Sample<16>` in the second position conflicts with that choice.

- Only records and predicates can declare generic parameters. Names in
  one list must be distinct and cannot shadow built-in types or top-level
  declarations. Value parameters and arm binders cannot shadow the
  predicate's generic parameters. A type parameter stands for one complete
  type, never a constructor. Type arguments may be scalars, byte types, records, or enclosing
  type parameters. Enums remain whole predicate parameters only.
- The argument for `const N: nat` must be a decimal word literal or the name
  of an enclosing constant parameter. No expressions or runtime facts
  are allowed. Using `N` in `uint<N>` requires 1 through 64 bits. This
  obligation follows the parameter through other declarations, even
  for unused fields. Other constant arguments need only fit a word.
- Apply each record to exactly its declared number and kinds of arguments.
  Equality requires the same declaration and equal arguments in order,
  even when a parameter does not occur in any field. For arity zero,
  omit the brackets. There are no defaults or partial applications.
- A predicate's parameter types must identify the outer record, enum,
  or byte type. The entry predicate cannot be generic. At each call, infer
  every generic parameter of the callee from the positional arguments, keeping
  the caller's parameters fixed. Explicit generic arguments at calls
  are not allowed.
- A generic body must work for every permitted substitution. In
  `expires_no_later`, both deadlines have type `Timestamp`, but
  comparing `a.resource == b.resource` would be an error: nothing
  guarantees that an arbitrary `T` supports equality. A literal
  compared directly with `uint<N>` for an unknown width must fit even
  at `N = 1`, so only 0 and 1 are accepted.
- If `resource` is a record with a scalar field `id`, bind
  `x.resource.id` at the entry, not `x.resource`. A path can contain
  at most 32 field names after its root. A type expression can have
  at most 32 nodes on any path, counting the outermost name and the
  leaf. An unsigned scalar and its width count as a single leaf,
  whether written `u64` or `uint<64>`. Lists of generic parameters and
  arguments have at most 32 items each, counting both types and
  constants.
  The compiler also [bounds expansion](DESIGN.md#named-requirements)
  independently of the bytecode limits.

See the [generics guide](GENERICS.md) for the substitution rule and
the distinction between VM slots and serialized fields.

### Enum bindings

In the [caveat policy](../examples/caveat.shk), the first binding selects
the variant and the second supplies its only possible payload:

```rust
entry satisfied {
    c = flag:0 [ReadOnly, ExpiresAt];
    c.ExpiresAt = word:1;
    r.is_read = flag:1;
    r.now = word:0;
}
```

An enum declares 1 to 256 distinct variant names. Each carries nothing
or one scalar. Use public zero padding for inactive unsigned payloads.
Match only a whole enum parameter. Qualify every arm
with its enum name and cover every variant exactly once.
Supply a binder if and only if the variant carries data.
It must differ from `_`, every parameter in scope, all top-level declaration
names, and built-in type names. The binder exists only in that arm.
Each arm tests one Boolean condition. An arm can call a predicate that
contains a match, but cannot contain another match directly. There are
no wildcard patterns, pattern guards, or constructor expressions.

List every variant exactly once in the selector binding. This list fixes
both the host's representation and the order of the generated tests.
Reordering declarations or arms cannot change the mapping. The list
does not assign wire tags. Only the entry can refer to a payload by a
path like `c.ExpiresAt`. A payload-free variant has no such binding.

| Selector | Variants | Interpretation |
| --- | --- | --- |
| `flag` | Exactly two | True selects the first name, false the second. |
| `word` | One to 256 | The unsigned word selects a zero-based position in the list. |

The host must recognize a complete value before filling slots. In particular,
an unknown wire tag cannot map to the second case by default. For each
word selector, the compiler additionally requires the index to be at most
the last position. This check applies outside the whole predicate, including
negated calls and matches, even if the predicate ignores the enum. On
complete inputs, an out-of-range index therefore denies the request.

The VM evaluates **all** arms. Supply every loaded slot, using public
padding for inactive payloads. The combined tests, arm bodies, and range
checks must fit the [machine limits](#validation-and-budget), even when
each arm would fit by itself. See [enum typing](TYPES.md#matching-an-enum)
for the lowering and the distinction between missing and inactive inputs.

### Core expressions

A semicolon starts a comment through the next CR, LF, or end of file.
Parentheses are separate tokens even without spaces. Read all other
tokens maximally. The colon and decimal digits in a slot or literal
must form one token. After any byte declarations, exactly one Boolean
expression must consume the remainder of the file.

```ebnf
policy  = { contract }, flag, EOF ;
contract = "(", ("exact" | "bounded"), hostView, constant, ")" ;
flag    = "true" | "false" | "flag:", byte
        | "(", "split", view, fields, tail, flag, ")"
        | "(", "not", flag, ")"
        | "(", ("and" | "or"), flag, flag, ")"
        | "(", ("eq.word" | "lt" | "le"), word, word, ")"
        | "(", ("bits.contains" | "bits.intersects"), scalarWord, scalarWord, ")"
        | "(", "eq.id", id, id, ")"
        | "(", "eq.bytes", view, view, ")"
        | "(", "within", scalarWord, scalarWord, scalarWord, ")"
        | "(", ("sum.eq" | "sum.lt" | "sum.le"), word, word, word, ")" ;
word    = scalarWord | "(", "len", view, ")" ;
fields  = "(", { segment }, ")" ;
segment = "(", (localWord | constant | "_"), constant, ")"
        | "(", "take", (localView | "_"), constant, ")" ;
tail    = "end" | "(", "rest", (localView | "_"), fields, ")" ;
scalarWord = "word:", byte | localWord | constant ;
constant = "const:", literal ;
localWord = "bits:", literal ;
view    = hostView | localView ;
hostView = "bytes:", byte ;
localView = "view:", literal ;
id      = "id:", byte ;
byte    = "0" | nonzero, [ digit, [ digit ] ] ;
literal = "0" | nonzero, { digit } ;
digit   = "0" | nonzero ;
nonzero = "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
```

A `byte` is a slot index from 0 to 255 within its own table. A `literal`
has at most 20 digits and a value at most 18446744073709551615
(`2^64 - 1`). Neither allows leading zeros. Thus `const:256` is valid,
but `word:256`, `flag:00`, `flag: 0`, `word:-1`, and
`const:18446744073709551616` are errors. The longest core token has
26 bytes: the six-byte `const:` prefix and 20 digits.

In the [core fingerprint](../examples/fingerprint.core.shk), the
declarations correspond to the types and bindings of the
[named entry](../examples/fingerprint.shk).

```text
(exact bytes:0 const:32)
(bounded bytes:1 const:64)
(eq.bytes bytes:1 bytes:0)
```

Declare every referenced byte slot exactly once. Additional declarations
are mandatory inputs even when unused. Only literals can supply bounds.
The compiler sorts declarations by slot, preserving the operand order in
the expression. Both examples above compile to [the same 32 bytes](#byte-contracts).
The [core upload window](../examples/upload-window.core.shk) and its
[named form](../examples/upload-window.shk) likewise agree. Both source
grammars restrict length terms to comparisons and sums.

In the [core frame](../examples/frame.core.shk), `split` takes the
source, prefix fields, tail, and Boolean body. The tail is `end`
for an exact match or a `rest` with a binder or discard and a list
of suffix fields. An integer field pairs a binding, literal, or
discard with its width in bits. A `take` counts bytes.

`bits:i` and `view:i` are separate local names scoped to the body.
Their numbers follow the literal grammar and need not fit a slot
index. Reject repeated live names within either namespace. Check
literal ranges and bit-test widths as in the named syntax. The
[core AArch64 policy](../examples/framed-add.core.shk) and its
[named version](../examples/framed-add.shk) compile to the same bytes.

## Inputs and evaluation

| Sort | Rust value | Permitted operations |
| --- | --- | --- |
| `flag` | `bool` | Logical negation, conjunction, and disjunction |
| `word` | `u64` | Unsigned equality, ordering, window membership, sum comparisons, and bit tests |
| `id` | `[u8; 16]` | Equality of all 16 bytes |
| `bytes` | `&[u8]` | Binary patterns, actual length, and whole-sequence equality |

Evaluate core arguments from left to right, including both sides of `and` and
`or`. A missing fact prevents execution even if the other operand determines
the result. Inputs are borrowed for one evaluation. No instruction can
read a clock, follow a pointer in input data, or call a host function.

`(within start width now)` tests `start <= now < start + width` using
mathematical addition. A zero width is always false. To implement this
without overflow, first reject `now < start`, then test
`now - start < width`. No time unit is implicit.

For a [sum comparison](ARITHMETIC.md), load the two addends `a` and `b`
in that order, then the other term `c`, even when `c` comes first in
the named source. Compare the mathematical sum with `c`. If the sum
exceeds `u64::MAX`, all three core comparisons return false. Negation
then works as usual: for example, `c < a + b` is true in that case.

| Named condition | Core comparison | Negate result? | Instructions |
| --- | --- | --- | ---: |
| `a + b == c` or `c == a + b` | `sum.eq` | No | 4 |
| `a + b != c` or `c != a + b` | `sum.eq` | Yes | 5 |
| `a + b < c` | `sum.lt` | No | 4 |
| `a + b <= c` | `sum.le` | No | 4 |
| `c < a + b` | `sum.le` | Yes | 5 |
| `c <= a + b` | `sum.lt` | Yes | 5 |

The counts assume scalar terms. Each length term replaces one scalar
load with a byte load followed by `len`, adding one instruction. Both
`len` and the optional `not` replace their operands in place. The peak
remains three values above the starting depth.

For a bit test, load `a` then `b`. Their bitwise AND, written `a & b`
below, selects just the bits set in both words. The instruction pushes
only a Boolean. Both tests cost three instructions including their
operands, with a peak of two words above the starting depth.

| Named condition | Core test | True when | When `b = 0` |
| --- | --- | --- | --- |
| `contains_bits(a, b)` | `bits.contains` | `(a & b) == b` | True |
| `intersects_bits(a, b)` | `bits.intersects` | `(a & b) != 0` | False |

For example, 5 and 3 have just bit 0 in common. They intersect, but
5 does not contain 3. An empty request mask would satisfy both the
containment and the veto in the upload policy. The separate check
`require r.requested != 0;` excludes it.

## Bytecode

Shikaku v0.2 bytecode begins with `53 48 4b` (ASCII `SHK`) and a one-byte
format marker. The marker is independent of the crate version.

| Marker (hex) | What follows | Opcodes (decimal) |
| --- | --- | --- |
| `01` | Scalar instructions | 0 through 15 |
| `02` | [Byte contracts](#byte-contracts), then instructions | 0 through 18 |
| `03` | Byte contracts, [splits](#split-encoding), then instructions | 0 through 18 |

Reject unknown or unsupported markers, even if the decision contains
only scalar instructions. The compiler selects `03` for any expanded
pattern, `02` for other programs with byte contracts, and `01` otherwise.

Each instruction starts with a one-byte opcode and a one-byte operand.
Opcode 14 alone consumes eight additional bytes, a little-endian `u64`.
There is no padding, terminator, or trailing data.
The opcode column is **decimal**. In a stack effect, the rightmost input
is on top. Lower values are preserved. Every instruction pushes exactly
one value.

| Opcode | Operand | Source | Stack inputs | Result |
| ---: | --- | --- | --- | --- |
| 0 | 0 or 1 | `false`, `true` | none | Boolean literal |
| 1 | i | `flag:i` | none | flags[i] |
| 2 | i | `word:i` | none | words[i] |
| 3 | i | `id:i` | none | ids[i] |
| 4 | n | `const:n` | none | n from 0 to 255, widened to a word |
| 5 | 0 | `not` | flag | Negation |
| 6 | 0 | `and` | flag, flag | Conjunction |
| 7 | 0 | `or` | flag, flag | Disjunction |
| 8 | 0 | `eq.word` | word, word | Equality |
| 9 | 0 | `eq.id` | id, id | Equality |
| 10 | 0 | `lt` | word a, word b | a < b |
| 11 | 0 | `le` | word a, word b | a <= b |
| 12 | 0 | `within` | word start, word width, word now | Window membership |
| 13 | 0 | `sum.eq` | word a, word b, word c | a + b == c |
| 13 | 1 | `sum.lt` | word a, word b, word c | a + b < c |
| 13 | 2 | `sum.le` | word a, word b, word c | a + b <= c |
| 14 | 0 | `const:n` | none | n from 256 to 2^64 - 1, in the next eight bytes |
| 15 | 0 | `bits.contains` | word a, word b | All bits of b occur in a |
| 15 | 1 | `bits.intersects` | word a, word b | At least one bit occurs in both |
| 16 | i | `bytes:i` | none | Reference to the declared view at slot i |
| 17 | 0 | `len` | bytes | Actual length in bytes as a word |
| 18 | 0 | `eq.bytes` | bytes, bytes | Equal lengths and equal contents |

Indices `i` range from 0 through 255. Each literal instruction has one encoding:
255 is `04 ff`, and 256 is `0e 00 00 01 00 00 00 00 00 00` in hex.
Reject a truncated wide instruction or one encoding a value below 256.
Reject every unlisted opcode and operand pair, including `14 1` and
`15 2` in decimal. No extension encoding is assigned here.

The next release targets a **soft freeze** of opcode and operand
assignments, stack effects, semantics, and costs. After experience with
that release, review whether to freeze the core permanently. The bytecode
container and opt-in extensions remain separate design decisions.

Valid v0.1 bytecode keeps its meaning and instruction count.
A v0.1 interpreter rejects opcodes 13, 14, and 15. Recompiling the [quota policy](../examples/quota.shk)
with v0.2 replaces the nine-instruction window expansion with four
instructions: `02 00 02 01 02 02 0d 02` in hex after the header.

For example, `(lt word:0 word:1)` encodes as
`53 48 4b 01 02 00 02 01 0a 00` in hex. For inputs 12 and 20 it returns
true. Reversing the loads changes the comparison.

Read the scalar rows alongside [`Op.encode` and `decodeBody`](../lean/Shikaku/Wire.lean),
then compare [`step` in Lean](../lean/Shikaku/Compiler.lean#L55) with
[`step` in Rust](../rust/src/lib.rs). The [worked stack trace](TUTORIAL.md#put-a-clock-on-it)
uses opcodes 2 and 12.

### Byte contracts

The [fingerprint](../examples/fingerprint.shk) compiles to the following
hex bytes. The first line gives the magic, marker, and row count.
The next two lines declare slots 0 and 1. The last line loads the
candidate first, loads the expected fingerprint, and compares them.

```text
53 48 4b 02 02 00
00 00 20 00 00 00 00 00 00 00
01 01 40 00 00 00 00 00 00 00
10 01 10 00 12 00
```

Immediately after marker `02` or `03`, read an unsigned little-endian 16-bit
count C in 1 through 256. Zero is invalid so a program without byte
contracts has only the original `01` encoding. Read exactly C consecutive
10-byte rows in strictly increasing slot order.

| Row offset | Size in bytes | Meaning |
| ---: | ---: | --- |
| 0 | 1 | Byte table slot, 0 through 255 |
| 1 | 1 | `00` for exactly N bytes, `01` for at most N bytes |
| 2 | 8 | N as an unsigned little-endian word |

Reject truncated tables, unknown tags, duplicate or unordered slots,
and loads without a contract or local binding. Both tags are valid at
N = 0. Gaps have no host contract. For `02` the instruction stream
follows the last row immediately. For `03` the split count follows it.
Every load of the same slot designates the same immutable view. A
16-byte view remains distinct from an ID. At the VM level, `len` yields
an ordinary word, so subsequent instructions check the word tag even
where the source grammars restrict how a length can be used.

Compare [the Lean representation](../lean/Shikaku/ByteWire.lean)
with [the Rust decoder](../rust/src/bytes.rs). The table contains
length obligations only. Names and nominal types remain part of the
separate [policy interface](INTERFACE.md). The scalar Rust API, C API,
Rust generator, and Wasm backend reject unsupported byte programs.

### Split encoding

In the [frame](../examples/frame.shk), the first split reads slot 0,
checks one field at each end, and binds the middle to view 255. Its
header is `00 01 00 02 ff 01 00` in hex.

After the host contracts read a little-endian `u16` split count in
1 through 1,024, then that many splits. Each split has the following
parts in order. All multibyte numbers in the program are unsigned
little-endian. The [input bit order](#binary-patterns) is independent.

| Part | Encoding |
| --- | --- |
| Source | One byte naming a host contract or an earlier view |
| Prefix field count | `u16` |
| Rest | `00` for none, `01` to discard, or `02` followed by a one-byte view destination |
| Suffix field count | `u16`, zero when there is no rest |
| Fields | All prefix fields, then all suffix fields, each list in memory order |

Each field starts with a one-byte tag. Width W and destination i
occupy one byte each. Value V and byte count K occupy eight each.

| Tag | Following operands in order | Meaning |
| --- | --- | --- |
| `00` | W | Skip W bits |
| `01` | W, i | Bind W bits to word i |
| `02` | W, V | Match V in W bits |
| `03` | K | Skip K bytes |
| `04` | i, K | Borrow K bytes as view i |

The decision follows the last split without another header. Reject
truncation, unknown tags, and invalid counts. Recheck widths 1 through
64, literal fit, alignment, and both fixed lengths against the
[current view](#binary-patterns). Use checked byte counts and track
partial bits separately so even a full `u64` byte bound is legal.
Derive each borrowed view's contract before validating later splits
and the decision.

Each destination must be fresh within its table across all expanded
splits. View destinations cannot overlap host contracts. At each
expansion the compiler visits fields in pattern order, choosing the
highest unused address in the relevant table. Skip host and earlier
local addresses. Reject a binding if no address remains.
Word and view loads (opcodes 2 and 16) resolve a local binding first.
A host cannot override it by supplying a longer table.

Lowering a nested read to an offset in the original host slot could
save a local view. But checking the offset against the slot alone
would let a short record borrow the trailer. Each read would also
need the inner bounds. Each split therefore names its immediate
source, so the bounds travel with the view. The
[Rust VM](../rust/src/patterns.rs) keeps up to 32 borrowed slices and
32 words in separate fixed tables, each entry carrying its address.
A lookup scans at most 32 locals. Repeated loads reuse the captured
value without copying input bytes or repeating the extraction. See
the [Lean wire format](../lean/Shikaku/PatternWire.lean) and
[validator](../lean/Shikaku/PatternVM.lean).

## Validation and budget

Start the decision with an empty stack. Reject any bad header, partial
instruction, unknown opcode, unexpected operand, stack underflow, type
mismatch, or stack deeper than 32 values. The final stack must hold
exactly one Boolean. Allow 1 to 1,024 steps in total. Each decision instruction,
including a wide literal, costs one step. Each split costs one step
plus one per fixed field, including literals, discards, and empty
spans. Contracts and rest bindings cost no additional steps. Splits
and their locals occupy no operand stack positions.

Let N count decision instructions, W count wide literal instructions,
C count contracts, and D count bytes in split headers and fields.
The instruction stream uses two bytes per instruction plus eight extra
bytes per wide literal. Each table starts with a two-byte count. A
split header takes at most seven bytes. A field or instruction takes
at most ten, giving these conservative bounds.

| Marker | Encoded bytes | Maximum file size in bytes |
| --- | --- | ---: |
| `01` | `4 + 2 * N + 8 * W` | `4 + 10 * 1024 = 10244` |
| `02` | `6 + 10 * C + 2 * N + 8 * W` | `6 + 10 * 256 + 10 * 1024 = 12806` |
| `03` | `8 + 10 * C + D + 2 * N + 8 * W` | `8 + 10 * 256 + 10 * 1024 = 12808` |

Count decoded steps separately. A short file can still exceed 1,024 steps.

For marker `01`, `Program::requirements()` gives the three scalar table
lengths and peak operand depth. For example, loading only `word:255`
requires 256 word slots and no flags or IDs. `Program::evaluate` checks
that the instruction budget covers N before checking the table lengths,
so `BudgetExceeded` takes precedence over `MissingInput`. Neither check
reads any fact value. These programs cost zero byte pairs.

Marker `02` uses `bytes::Program::requirements()`, which also reports
the byte table length and the total reservation in byte pairs. Marker
`03` uses `patterns::Program::requirements()`, adding counts of local
words, local views, and byte reads. Reject more than 32 locals of
either kind, even in disjoint scopes. For all three formats,
`instruction_count()` reports total steps.

During validation, keep the declared slot of each byte reference on
the stack. For two references with maximum lengths A and B, unequal
actual lengths decide equality without reading any content. If the
lengths agree, their common value cannot exceed `min(A, B)`. Reserve
that many pairs for **each** equality, even for unequal exact lengths,
repeated comparisons, and inactive arms. Reject a total greater than
`2^64 - 1`. A load or length query compares no pairs. Derive the total
from the bytecode alone. Validation needs neither host data nor storage
proportional to any declared length.

For each bound or literal integer of width w starting r bits into a
byte, the last bit lies within the first `r + w` bits. Round up to
whole bytes and reserve `ceil((r + w) / 8)` reads. Count overlapping
reads separately. The frame's count starts four bits into a byte and
needs two reads. A 64-bit field there needs nine. Discards, spans, and
rests reserve no reads. Whole-view comparisons still reserve pairs,
using the derived bounds for local views.

| Policy | File bytes | Steps | Peak operands | Byte pairs | Byte reads |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Fingerprint](../examples/fingerprint.shk) | 32 | 3 | 2 | 32 | 0 |
| [Upload window](../examples/upload-window.shk) | 26 | 5 | 3 | 0 | 0 |
| [Frame](../examples/frame.shk) | 84 | 15 | 3 | 0 | 6 |
| [Framed ADD](../examples/framed-add.shk) | 136 | 35 | 7 | 0 | 10 |

For markers `02` and `03`, check these conditions in order before
recognition or execution. Stop on the first error.

1. The instruction budget covers all steps.
2. The byte pair budget covers the entire reservation. Even an empty
   fingerprint candidate requires a budget of 32 pairs.
3. For `03`, the read budget covers every split.
4. All four host tables are long enough. For each scalar table use the
   largest **loaded host** index plus one, or zero for no host loads.
   For the byte table use the largest **declared host** index plus one.
   An unused byte input at 255 still requires 256 elements.
5. Every declared view meets its length contract. Distinguish a
   present empty slice from a missing slot. Check only the declared
   slots, leaving gaps unconstrained.

For `03`, recognize each split in order on the admitted snapshot.
Before reading a field, check the actual source length n against the
prefix and suffix lengths P and S in bytes. Require `n >= P + S`
with a rest and equality without one. The middle is
`[P, n - S)`, possibly empty. A length or literal mismatch returns
`RecognitionFailed` and no bindings escape. This applies even to
unused fields, negated calls, alternatives, and inactive match arms.
Only a complete match reaches the Boolean decision.

Execute on that same borrowed snapshot. The header, validation, and
admission checks are outside the execution budgets.
These budgets bound logical work and give no timing guarantee. There
are no jumps, partial results, resumptions, or refunds. A missing input
or failed contract yields an error even under negation. Only a
successful `true` can authorize a request.
