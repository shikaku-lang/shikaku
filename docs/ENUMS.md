# Sum types: enums and exhaustive matching

**Design proposal.** [Shikaku v0.1](GRAMMAR.md) does not accept this syntax.
The first example checks one first-party caveat from a macaroon.

```rust
struct Timestamp(u64);

enum Caveat {
    ReadOnly,
    ExpiresAt(Timestamp),
}

struct Request {
    is_read: bool,
    now: Timestamp,
}

predicate satisfied(c: Caveat, r: Request) {
    require match c {
        Caveat::ReadOnly => r.is_read,
        Caveat::ExpiresAt(deadline) => r.now < deadline,
    };
}
```

A request has a read flag **and** a time. A caveat is a restriction on
the method **or** a deadline. A `struct` is a product: it contains one
value for each field. An `enum` is a sum: it contains one named variant
and exactly the data that variant requires.

A credential can impose **both** restrictions. For the
[read before time 100](MODES.md#example-read-access-before-time-100)
example, check `ReadOnly` and `ExpiresAt(100)` separately, then require
both results. A read at 99 passes, a write at 99 fails the first check,
and a read at 100 fails the second. Do not combine the two caveats with
`or` just because an enum represents alternatives.

This is enough to specify one restriction without type parameters,
lists, cryptographic operations, or an issuer. A verifier for a whole
macaroon needs additional machinery, including bounded traversal of the
authenticated caveats in order. The application chooses the meaning of
`satisfied`; the credential chooses a case and supplies its data.

**Sum types and generics are independent.** `Caveat` is
one concrete type. A declaration like `Lease<T>` can describe a family
of records without a single enum. `Option<T>` would use both features.

## Decisions for the first implementation

| Question | Proposed rule |
| --- | --- |
| How many constructs express a choice? | One: a closed, nominal `enum` with at least one uniquely named variant. No separate union syntax, structural subtyping, or implicit conversions. |
| What can a variant carry? | Nothing or one existing scalar value at first, including a named scalar. Add a named record for several fields when nested data is available. |
| Where can a value occur? | Allow an enum as a predicate parameter, including at the entry. Pass it whole to helpers of the same declared type. |
| What can inspect it? | A flat, exhaustive `match` in a requirement. Every arm produces a Boolean. No fallthrough, guards, wildcard, or nesting initially. |
| What can a binder see? | Bind the payload only in its own arm. Require a fresh name. Use the ordinary nominal comparison rules there. |
| How does construction work? | Start with recognized host inputs. General constructor expressions and destructuring elsewhere can wait. |
| What changes in the VM? | Nothing for the example below. A general lowering must respect v0.1 bytecode limits and account for all eager loads. |

Preserve [v0.1 programs](GRAMMAR.md#named-policies) that already use
`enum` or `match` as identifiers. Recognize the new keywords in
declaration and match positions, or version the source grammar if
necessary. This example needs no new bytecode instructions.

## Checking a match

```rust
// Two valid declarations.
struct Duration(u64);
enum Different { ExpiresAt(Duration) }

// Invalid arm in a match on Caveat: wrong enum.
Different::ExpiresAt(delta) => r.now < delta,
```

Resolve the scrutinee's declaration first. Look up each variant in that
declaration, check the presence and type of its payload, and mark its
position as covered. Reject duplicate arms immediately. After the last
arm, report the names of any uncovered variants. Check every arm even
if a particular caller always supplies the same constructor.

For `Caveat::ExpiresAt(deadline)`, bind `deadline : Timestamp` and
check `r.now < deadline`. Neither that name nor a field such as
`c.deadline` exists outside the arm. If the declared payload were
`Duration`, the comparison would fail independently of coverage.

Keep three identities distinct:

| Identity | Example | Lifetime |
| --- | --- | --- |
| Source constructor | `Caveat::ReadOnly` | Resolved against the declared enum |
| Checked position | One of two valid positions | Local to the compiler's representation |
| Wire tag | Field number 0 in the example below | Stable across renames and reordering |

A dense position is useful for checking coverage. Never use declaration
order to assign protocol numbers. A program and its host bindings must
agree on the VM representation even if the wire tags are unchanged.

## Representing user declarations in Lean

For this fixed example, an ordinary Lean `inductive Caveat` suffices.
The compiler, however, learns a user's variant names only when it reads
the policy. The Lean compiler cannot check coverage of those names for
us. We can make the result of our own check useful to later passes:

```lean
import Init

namespace Checked

-- A checked declaration determines the payload type at each position.
structure EnumDesc where
  count : Nat
  payload : Fin count → Type

-- A value carries the payload of its own variant. Use Unit for no payload.
abbrev Value (d : EnumDesc) := (i : Fin d.count) × d.payload i

-- Each arm checks its own payload given the same request facts.
abbrev Arms (d : EnumDesc) (F : Type) := (i : Fin d.count) → d.payload i → F → Bool

def eval {d : EnumDesc} {F : Type} (arms : Arms d F) (v : Value d) (f : F) : Bool :=
  arms v.1 v.2 f

end Checked
```

Lean's [dependent pair][sigma] couples a position with a payload of
the right type. The function type `Arms` describes the meaning of a checked
table, not functions passed into Shikaku. It provides a branch for every
valid position. It cannot tell whether the parser silently overwrote
a duplicate, so prove the coverage check against the original arms.
Use the resolved declaration identity for nominal equality, even if two
declarations have identical payloads.

In the executable compiler, store first-order branch syntax and
Shikaku type codes. Interpret those codes as Lean types for the model.
Lean's [certified type checker][checker] shows how to return evidence of
a typing judgment. Its [typed interpreter][interp] illustrates the next
step: make ill-typed operations unrepresentable after checking. Neither
requires a new dependency or dependent types in the policy language.

## Lowering one match to Shikaku v0.1 bytecode

Use flag 0 to mean "the recognized case is ReadOnly." Flag 1 holds
`is_read`. Words 0 and 1 hold `now` and `deadline`. This is an example
binding contract for two cases, not a wire encoding. The host must
recognize the complete value **before** assigning the flag. An unknown
tag cannot take the other branch by default.

The resulting [core expression](GRAMMAR.md#core-expressions) is:

```text
(or (and flag:0 flag:1)
    (and (not flag:0) (lt word:0 word:1)))
```

The source match selects one arm. [The VM](GRAMMAR.md#inputs-and-evaluation)
evaluates both. It loads both words even for `ReadOnly`. Omitting them
causes a missing-input error. Initialize every loaded slot and charge
both arms. Use fixed, public padding for inactive payloads. Still require
all actual inputs of the selected arm: a missing deadline is not zero.

| Recognized case | Flags 0, 1 | Words 0, 1 | Result with budget 10 |
| --- | --- | --- | --- |
| `ReadOnly`, read | true, true | 0, 0 | Allow |
| `ReadOnly`, write | true, false | 99, 100 | Deny |
| `ExpiresAt(100)` at 99 | false, false | 99, 100 | Allow |
| `ExpiresAt(100)` at 100 | false, true | 100, 100 | Deny |
| `ReadOnly`, read | true, true | absent | Input error |

These cases exercise the Rust VM with the hand-lowered core expression.
Its cost is 10 instructions, 24 bytes including the header, and a peak
stack depth of four. Budget 9 fails even for a read. For more than two
cases, a dense index needs an explicit range check before use. An
out-of-range index must not become Boolean false that `!` could invert.

### A small proof to replay

This Lean example uses the existing [bytecode correctness
theorem](../lean/Shikaku/Wire.lean). After `lake build` in `lean/`,
save the block as a temporary Lean file and run `lake env lean` on it.

```lean
import Shikaku.Wire

namespace Shikaku.CaveatExample

inductive Caveat where
  | readOnly
  | expiresAt (deadline : Nat)

def satisfied (read : Bool) (now : Nat) : Caveat → Bool
  | .readOnly => read
  | .expiresAt t => decide (now < t)

-- Flag 0 selects ReadOnly. The other arm compares words 0 and 1.
def rule : Expr .flag :=
  .or (.and (.flag 0) (.flag 1))
      (.and (.not (.flag 0)) (.lt (.word 0) (.word 1)))

-- Set only the selected arm's inputs. All inactive inputs come from pad.
def bind (read : Bool) (now : Nat) (pad : Facts) : Caveat → Facts
  | .readOnly =>
    { pad with flags := fun i => if i == 0 then true else
        if i == 1 then read else pad.flags i }
  | .expiresAt t =>
    { pad with
      flags := fun i => if i == 0 then false else pad.flags i
      words := fun i => if i == 0 then now else
        if i == 1 then t else pad.words i }

-- Pin the bytes independently and require the exact instruction count.
def bytes : List UInt8 := [
  0x53, 0x48, 0x4b, 1, 1, 0, 1, 1, 6, 0, 1, 0, 5, 0,
  2, 0, 2, 1, 10, 0, 6, 0, 7, 0
]

theorem checked (read : Bool) (now : Nat) (pad : Facts) (c : Caveat) :
    execute (bind read now pad c) bytes 10 = some (satisfied read now c) := by
  -- Check the hand-written bytes and the budget against the compiler.
  -- These are the two premises needed to replace execution with evaluation.
  have built : assemble rule = some bytes := by rfl
  have cost : (compile rule).length = 10 := by rfl
  rw [bytecode_correct _ _ _ _ built (Nat.le_of_eq cost)]

  -- In each case the selector makes the other conjunction false,
  -- so its padding disappears without any assumptions about its value.
  cases c <;> simp [rule, Expr.eval, bind, satisfied]

end Shikaku.CaveatExample
```

The theorem quantifies over **every** padding table. Holding the selected
caveat and its inputs fixed, changing any inactive value cannot change the
decision. This proves the hand lowering for this one policy on total
Lean tables. It does not verify the parser, the host adapter, the Rust
VM, or a compiler for arbitrary matches.

To generalize, require that all arms are pure, total on complete tables,
and within the combined resource limits. Show that the lowering preserves
the selected result for every well-formed input and every padding table.
Revisit eager lowering if an unselected arm could fail or perform an
observable operation. A conditional instruction would be a separate
VM design decision.

## Proofbuf: one field selects one variant

Use a message containing exactly one field. Give each variant an explicit
stable field number, allow gaps, and never reuse a retired number. A tag
selects the variant and the wire type describes its payload. No second
discriminant is needed. This profile writes both fields as critical.

| Case | Field number | Wire type | Complete message (hex) |
| --- | ---: | --- | --- |
| `ReadOnly` | 0 | Message, length zero | `1d 01` |
| `ExpiresAt(100)` | 1 | Unsigned integer | `35 c9` |

These are example Proofbuf messages, not the standard macaroon encoding.
For a [field header][header], combine the field number, critical bit, and
wire type as `(number << 4) | (critical << 3) | wire_type`. The two
headers are 14 and 26 in decimal. Here [vint64][vint] encodes each small
integer `n` as `2*n + 1`. That gives header bytes `1d` and `35`, the
length zero as `01`, and 100 as `c9`.

Both cases round-trip with [Proofbuf's Rust derive][derive] using an
empty record payload, `ReadOnly(Empty {})`, and `ExpiresAt(u64)`.
This tests one candidate encoding. It does not require native derive
support for a Rust unit variant or decide Proofbuf's standard encoding.

**Proposed default:** use the empty message for a payload-free case,
even if every current variant lacks a payload. This keeps the enclosing
wire type stable if a later variant carries data. An all-numeric encoding
might be useful for a separate protocol profile, but should never appear
automatically because the last payload was removed.

| Other input (hex) | Expected recognition result |
| --- | --- |
| Empty | Reject: no variant. An empty payload still needs its field header. |
| `1d 01 35 c9` or `1d 01 1d 01` | Reject: two choices, even if identical. |
| `15 01` or `35` | Reject: wrong wire type or truncated payload. |
| `1d 05 15 01` | Reject: the empty record has unexpected contents. |
| `45 55` or `55 55` | Reject: unknown tag 2, respectively noncritical or critical. |

The same Rust experiment rejected each of these inputs. The decoder
[checks completion][decoder] of the inner and outer messages. Keep this
strict behavior even when a protocol allows unknown noncritical metadata
elsewhere. The [Proofbuf draft][draft] requires processing unknown nested
messages to detect critical descendants.

An unknown restriction is an error during full recognition, before
policy evaluation. It cannot be ignored, treated as a default case, or
returned as a Boolean. A diagnostic reader may report the unknown tag.
It has no value of type `Caveat` to pass to the policy.

An upgrade test: add `ForJob(JobId)` at critical tag 2, with a
16-byte ID. The new reader must still recognize both old messages. An
old reader must reject the new case, and recompiling the original policy
must report the missing arm. These are three distinct compatibility
questions: preservation of bytes, recognition, and exhaustiveness.

## Why no separate union?

[Rust enums][rust-enum] give the whole choice a name and permit a
different payload for each case. This is a tagged sum in the type
theory sense. No additional syntax for overlapping memory or for an
untagged `A | B` type is needed. Two variants can even have the same
payload type and still mean different things, such as `Before(Timestamp)`
and `After(Timestamp)`.

[Cap'n Proto enums][cap-enum] use numeric ordinals for payload-free
cases. Its [unions][cap-union] share storage within a struct, with a
[16-bit discriminant][disc] and the lowest-numbered member selected by
default. Sharing fields around the choice is useful. In Shikaku, write
a record containing the enum, for example
`struct Rule { caveat: Caveat, issuer: IssuerId }`. Account for that
wrapper in the wire schema from the start.

Adopt the distinction between an unknown discriminant and a known
case, illustrated in the Cap'n Proto [C++ guide][cap-cpp] and
[Rust API][cap-unknown]. Compare Protobuf's [open and closed
enums][proto-enum] and its [last-member rule for `oneof`][proto-oneof].
A restriction must never depend on which of two competing fields was last.

## Acceptance criteria

- Check the opening example with no generic declarations. Reject wrong
  enum names, duplicate or missing arms, shadowing, payload mismatches,
  and out-of-scope binders. Adding a variant must force a policy review.
- Reproduce the two wire cases and all rejection cases. Reorder the
  declarations without changing tags or bytes. Never accept a new case
  under an old policy, including under negation.
- Match the hand-lowered decisions, input errors, and exact budget.
  Prove independence from inactive inputs for the generated lowering.
  Keep the existing [ShellGuard fixture](AUDIT.md) unchanged.

[sigma]: https://lean-lang.org/doc/reference/latest/Basic-Types/Tuples/
[checker]: https://lean-lang.org/examples/1900-1-1-a-certified-type-checker/
[interp]: https://lean-lang.org/examples/1900-1-1-the-welltyped-interpreter/
[header]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf/src/field/header.rs
[vint]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf/src/vint64.rs#L160-L173
[derive]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf_derive/src/message.rs#L75-L105
[decoder]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf/src/decoder.rs#L95-L148
[draft]: https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/spec/draft-proofbuf-spec.md#critical-bit
[cap-enum]: https://capnproto.org/language#enums
[cap-union]: https://capnproto.org/language#unions
[disc]: https://github.com/capnproto/capnproto/blob/a375659ea6f8edb55e077b85b3aa0e94dfa573b8/c%2B%2B/src/capnp/schema.capnp#L109-L123
[cap-cpp]: https://capnproto.org/cxx.html#enums
[cap-unknown]: https://docs.rs/capnp/latest/capnp/struct.NotInSchema.html
[proto-enum]: https://protobuf.dev/programming-guides/enum/
[proto-oneof]: https://protobuf.dev/programming-guides/proto3/#oneof-features
[rust-enum]: https://doc.rust-lang.org/reference/items/enumerations.html
