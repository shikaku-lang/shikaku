# Shikaku v0.1

For a first program, [walk through a retry](TUTORIAL.md). To find
the implementation of a rule, use the [source map](README.md#follow-the-code).

This document specifies the text accepted by the reference compiler and
the bytes accepted by the interpreter. The language is a quantifier-free,
many-sorted fragment of first-order logic. Its only free variables are
the indexed facts. Two input syntaxes share the same typed core and
bytecode. The named syntax is experimental. See the [type system](TYPES.md)
for a worked example of type checking and erasure.

The language and [bytecode](#bytecode) share the major and minor
versions of the [`shikaku` crate](../rust/Cargo.toml). For the 0.1.x
series, both are Shikaku v0.1. The compiler reads `status.shk` and
writes `status.shkc`. The interpreter checks the header, not the filename.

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

```ebnf
module      = { record | scalar | enumeration | predicate | entry }, EOF ;
record      = "struct", name, [ typeParams ], "{", namedList, "}" ;
scalar      = "struct", name, "(", ("u64" | "id"), ")", ";" ;
enumeration = "enum", name, "{", variant, { ",", variant }, [ "," ], "}" ;
variant     = name, [ "(", name, ")" ] ;
typeParams  = "<", name, { ",", name }, [ "," ], ">" ;
typeExpr    = name, [ "<", typeExpr, { ",", typeExpr }, [ "," ], ">" ] ;
namedList   = named, { ",", named }, [ "," ] ;
named       = name, ":", typeExpr ;
predicate   = "predicate", name, [ typeParams ], "(", namedList, ")", "{",
              requirement, { requirement }, "}" ;
requirement = "require", (condition, { "||", condition } | [ "!" ], matchExpr), ";" ;
matchExpr   = "match", name, "{", arm, { ",", arm }, [ "," ], "}" ;
arm         = name, "::", name, [ "(", name, ")" ], "=>", condition ;
condition   = [ "!" ], (operand | call)
            | operand, comparison, (operand | byte)
            | byte, comparison, operand
            | operand, "<=", operand, "<", operand
            | field, "+", field, "<=", field
            | "within", "(", operand, ",", (operand | byte), ",", operand, ")" ;
comparison  = "==" | "!=" | "<" | "<=" ;
operand     = field | name ;
call        = name, "(", name, { ",", name }, [ "," ], ")" ;
field       = name, ".", name, { ".", name } ;
entry       = "entry", name, "{", binding, { binding }, "}" ;
binding     = field, "=", ("flag" | "word" | "id"), ":", byte, ";"
            | name, "=", ("flag" | "word"), ":", byte,
              "[", name, { ",", name }, [ "," ], "]", ";" ;
```

`//` comments run to CR, LF, or EOF. Semicolons terminate statements.
Read ASCII names maximally: a letter or underscore, then letters, digits,
or underscores, up to 64 bytes total. Reserve `struct`, `predicate`,
`require`, `entry`, and `within`. The words `enum` and `match` are contextual:
`enum` introduces a declaration and `match` followed by a parameter name
introduces a match. A field `enum.match` and a call `match(r)` remain
valid. Punctuation separates tokens. Both characters of a two-character
operator, including `::` and `=>`, must be adjacent. In a type expression,
`>>` closes two nested applications. In a requirement, `<` still means
strict ordering. The decimal rule for `byte` is given below.

- Declarations may appear in any order. Record, scalar, enum, and predicate
  names share a namespace with the built-in types. Field names are
  unique in a record, as are parameter names in a predicate.
- Fields may contain scalars, records, or type parameters. Record declarations
  cannot depend on themselves, even indirectly or with changed type arguments.
  Scalars are `bool`, `u64`, `id`, and named wrappers. A declaration like
  `struct JobId(id);` gives the representation a distinct type.
  Equality and inequality require two words or two identifiers of the
  same nominal type. Ordering requires words of the same type.
- An operand is a path to a scalar field or a scalar bound by the current arm.
  Used alone or with `!`, the operand must be Boolean. The chain
  `a <= b < c` means `(a <= b) and (b < c)`. All three operands have
  the same word type.
  In `within(start, width, now)`, the endpoints must have the same word
  type. The width may be any word type. The host must supply the
  correct units; the compiler does not infer units from type names.
- A binary comparison may use a decimal byte on either side of a word
  operand. A window width may also be a decimal byte. The compiler
  widens the literal to a word without allocating a host slot. The
  endpoints of a window and all operands of a chain remain paths.
- `a + b <= c` compares the mathematical sum with an inclusive bound.
  All three operands must be plain `u64` record fields, including
  nested fields. Literals, match binders, and nominal words are not
  allowed here. The entire condition is Boolean; there is no standalone
  sum, chaining, or other comparison operator for a sum. It can appear in
  an alternative or match arm. To negate it, negate a predicate call.
  See [the nine-instruction lowering](ARITHMETIC.md#check-the-cost).
- A requirement such as `require a.ok || !b.ok || check(c);` succeeds
  if any alternative holds. Each `!` binds only to its flag or call.
  Group alternatives to the right and evaluate every branch in source
  order. A match is a whole requirement. Use a helper predicate to
  include a match or several requirements in one alternative.
- Parameters have record or enum types. Calls pass whole parameters by
  position, with matching nominal types. Predicates cannot capture caller names.
  A module has at most 32 predicates, all reachable from the single
  entry predicate, and no direct or indirect recursion.
- Bind every scalar leaf, enum selector, and payload exactly once at
  the entry. Use distinct slots within each table: `flag` for Booleans, `word` for
  unsigned words, and `id` for identifiers. Bindings are explicit even
  for unused inputs; only loads affect the VM's input requirements.
- A nonempty block means all its requirements must hold. For three
  requirements the tree is `(and a (and b c))`. A call expands to one
  subtree. Declaration order does not affect the result; changing
  clause order or grouping can change the bytes and peak stack depth.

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

- Only records and predicates can declare type parameters. Names in
  one list must be distinct and cannot shadow built-in types or top-level
  declarations. Value parameters and arm binders cannot shadow the
  predicate's type parameters. A type parameter stands for one complete type, never a
  constructor. Type arguments may be scalars, records, or enclosing
  type parameters. Enums remain whole predicate parameters only.
- Apply each record to exactly its declared number of type arguments.
  Equality requires the same declaration and equal arguments in order,
  even when a parameter does not occur in any field. For arity zero,
  omit the brackets. There are no defaults or partial applications.
- Predicate value parameters must have a known outer record or enum
  type. The entry predicate cannot be generic. At each call, infer
  every callee type parameter from the positional arguments, keeping
  the caller's parameters fixed. Explicit type arguments at calls
  are not allowed.
- A generic body must work for every permitted substitution. In
  `expires_no_later`, both deadlines have type `Timestamp`, but
  comparing `a.resource == b.resource` would be an error: nothing
  guarantees that an arbitrary `T` supports equality.
- If `resource` is a record with a scalar field `id`, bind
  `x.resource.id` at the entry, not `x.resource`. A path can contain
  at most 32 field names after its root. A type expression can have
  at most 32 nodes on any path, counting the outermost name and the
  leaf. Lists of type parameters and type arguments have at most 32
  items each.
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
or one scalar. Match only a whole enum parameter. Qualify every arm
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
must form one token. Exactly one Boolean expression must consume the file.

```ebnf
policy  = flag, EOF ;
flag    = "true" | "false" | "flag:", byte
        | "(", "not", flag, ")"
        | "(", ("and" | "or"), flag, flag, ")"
        | "(", ("eq.word" | "lt" | "le"), word, word, ")"
        | "(", "eq.id", id, id, ")"
        | "(", "within", word, word, word, ")" ;
word    = "word:", byte | "const:", byte ;
id      = "id:", byte ;
byte    = "0" | nonzero, [ digit, [ digit ] ] ;
digit   = "0" | nonzero ;
nonzero = "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
```

A `byte` must also have numeric value at most 255. For example, `flag:0`
is valid. `flag:00`, `flag: 0`, `word:-1`, and `const:256` are errors.
A slot index starts at zero within its own table. A constant is a literal,
not a slot. There are no implicit conversions.

## Inputs and evaluation

| Sort | Rust value | Permitted operations |
| --- | --- | --- |
| `flag` | `bool` | Logical negation, conjunction, and disjunction |
| `word` | `u64` | Unsigned equality, ordering, and window membership |
| `id` | `[u8; 16]` | Equality of all 16 bytes |

Evaluate arguments from left to right, including both sides of `and` and
`or`. A missing fact prevents execution even if the other operand determines
the result. Inputs are borrowed for one evaluation. No instruction can
read a clock, follow a pointer in input data, or call a host function.

`(within start width now)` tests `start <= now < start + width` using
mathematical addition. A zero width is always false. To implement this
without overflow, first reject `now < start`, then test
`now - start < width`. No time unit is implicit.

## Bytecode

Shikaku v0.1 bytecode begins with `53 48 4b 01` (hex). This is ASCII
`SHK` followed by the fixed format marker `01`. The marker does not
encode the crate version.

Each instruction has a one-byte opcode and a one-byte operand. There are
no variable-length fields, padding, terminators, or trailing data.
The opcode column is **decimal**. In a stack effect, the rightmost input
is on top. Lower values are preserved. Every instruction pushes exactly
one value.

| Opcode | Operand | Source | Stack inputs | Result |
| ---: | --- | --- | --- | --- |
| 0 | 0 or 1 | `false`, `true` | none | Boolean literal |
| 1 | i | `flag:i` | none | flags[i] |
| 2 | i | `word:i` | none | words[i] |
| 3 | i | `id:i` | none | ids[i] |
| 4 | n | `const:n` | none | n widened to a word |
| 5 | 0 | `not` | flag | Negation |
| 6 | 0 | `and` | flag, flag | Conjunction |
| 7 | 0 | `or` | flag, flag | Disjunction |
| 8 | 0 | `eq.word` | word, word | Equality |
| 9 | 0 | `eq.id` | id, id | Equality |
| 10 | 0 | `lt` | word a, word b | a < b |
| 11 | 0 | `le` | word a, word b | a <= b |
| 12 | 0 | `within` | word start, word width, word now | Window membership |

For example, `(lt word:0 word:1)` encodes as
`53 48 4b 01 02 00 02 01 0a 00` in hex. For inputs 12 and 20 it returns
true. Reversing the loads changes the comparison.

Read the table alongside [`Op.encode` and `Op.decode`](../lean/Shikaku/Wire.lean),
then compare [`step` in Lean](../lean/Shikaku/Compiler.lean#L50) with
[`step` in Rust](../rust/src/lib.rs#L396). The [worked stack trace](TUTORIAL.md#put-a-clock-on-it)
uses opcodes 2 and 12.

## Validation and budget

Start with an empty stack. Reject any bad header, partial instruction,
unknown opcode, unexpected operand, stack underflow, type mismatch, or
stack deeper than 32 values. The only valid final stack contains one
Boolean. There must be 1 to 1,024 instructions, so the longest program
is 2,052 bytes including the header. Each atom and operator in the
expanded core expression contributes one instruction.

The Rust API exposes the required table lengths and peak operand depth
through `Program::requirements()`. A program that loads only `word:255`
still needs 256 word slots. The flag and ID tables can be empty in that
case. A required slot that is absent is an evaluation error.

A validated program of N instructions requires a budget of at least N.
The header and validation pass are outside that budget. Before the
first instruction, `Program::evaluate` checks the budget, then the three
table lengths. `BudgetExceeded` takes precedence over `MissingInput`.
Neither check reads a fact value. There are no jumps,
partial results, resumptions, or refunds. Execution errors are distinct
from `false` in the API. Neither authorizes a request.
