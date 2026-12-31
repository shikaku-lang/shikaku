# Sum types: enums and exhaustive matching

An `enum` describes a choice. Each value belongs to exactly one named
case, called a *variant*, and carries the data that case needs. A
`match` tells Shikaku how to answer a question for each possible case.

## Why call it a sum?

Suppose a request tells us **both** whether the operation is a read
**and** when it happens. A `struct` gives us one field for each fact.
To make the counting easy, consider only ticks 91 through 100.
With two choices (read or write) and ten ticks we can describe
2 x 10 = 20 requests. This is a *product type*.

Now consider a restriction on the request. It can require a read
**or** set a deadline. The read-only case needs no further data. The
deadline case needs a tick. With the same ten ticks we can describe
1 + 10 = 11 restrictions. This is a *sum type*.

## Check one restriction on a request

A macaroon is a credential that can carry restrictions called *caveats*.
A *first-party* caveat is one the service can check itself. In the
[caveat policy](../examples/caveat.shk), the host supplies one such
caveat and the request. Try a write at tick 99. Would it pass a
read-only restriction? What about a deadline of 100?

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

entry satisfied {
    c = flag:0 [ReadOnly, ExpiresAt];
    c.ExpiresAt = word:1;
    r.is_read = flag:1;
    r.now = word:0;
}
```

`ReadOnly` fails because `r.is_read` is false. `ExpiresAt(100)` passes
because 99 is less than 100. Only that arm binds a `deadline`. The
[Shikaku v0.2 frontend](GRAMMAR.md#enum-bindings) requires an
*exhaustive* match with exactly one arm for each variant.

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

## Binding a choice to host inputs

In `c = flag:0 [ReadOnly, ExpiresAt];`, the list gives the host and
compiler a shared order. True selects the first name, false the second.
Only `ExpiresAt` has a payload, so only it needs a separate slot.
The entry assigns it `word:1`. Reordering declarations or arms leaves
this contract intact. Reordering the **binding list** changes it.

For a larger choice, use a word. Here is an illustrative replacement
binding after adding `ForJob(id)` to the enum and a third arm to the rule:

```rust
    c = word:2 [ReadOnly, ExpiresAt, ForJob];
    c.ExpiresAt = word:1;
    c.ForJob = id:0;
```

Now word 2 holds 0, 1, or 2. The compiler adds `word:2 <= 2` outside
the entire entry predicate. An invalid ordinal therefore denies even
if the rule negates a helper that matches `c`. The guard also applies
to an unused enum parameter. The compiler compares the full input word
with the last valid position, so 256 variants need literal 255, not
a count that would wrap to zero in a byte.

A closed enum has 1 to 256 unique variants. Each can carry one scalar,
including a named scalar, or none. An enum can be a predicate parameter
and pass whole to a helper of the same nominal type. There are no
constructors, nested payloads, wildcard arms, or pattern guards. The
keywords `enum` and `match` remain usable as names outside declaration
and match positions. See the [grammar](GRAMMAR.md#named-policies).

## Checking a match

```rust
// Two valid declarations.
struct Duration(u64);
enum Different { ExpiresAt(Duration) }

// Invalid arm in a match on Caveat: wrong enum.
Different::ExpiresAt(delta) => r.now < delta,
```

The checker resolves the parameter's declaration first. It rejects a
wrong enum qualifier, an unknown variant, or a duplicate arm. It lists
any missing variants by name. After coverage succeeds, the checker
checks each arm, including its binder and payload type, even if the
host always supplies the same variant.

For `Caveat::ExpiresAt(deadline)`, bind `deadline : Timestamp` and
check `r.now < deadline`. The name `deadline` exists only in that arm,
and `c.ExpiresAt` is only an entry binding. If the declared payload were
`Duration`, the comparison would fail independently of coverage.

Keep three identities distinct:

| Identity | Example | Lifetime |
| --- | --- | --- |
| Source constructor | `Caveat::ReadOnly` | Resolved against the declared enum |
| Selector position | First name in the list, represented by true | Fixed by the entry binding |
| Wire tag | Field number 0 in the example below | Stable across renames and reordering |

A dense position is useful for checking coverage. Never use declaration
order to assign protocol numbers. A program and its host bindings must
agree on the VM representation even if the wire tags are unchanged.

## Representing user declarations in Lean

For the fixed example, an ordinary [Lean inductive type](../lean/Shikaku/Caveat.lean)
lets us state the intended decision by cases. For an arbitrary policy,
the compiler first learns the names from the file. The
[parser](../lean/Shikaku/Surface/Parser.lean) keeps every arm, including
duplicates, so the checker can see the original list.

[`checkCoverage_iff`](../lean/Shikaku/Surface/Coverage.lean) proves that
the check succeeds precisely when the supplied names are a permutation
of the expected names. The frontend checks the selector order against
the unique declaration names, then the match arms against that order.
A dictionary alone could silently replace an earlier arm with a duplicate.

[`lowerCases`](../lean/Shikaku/Surface.lean) visits each position in
selector order, checks the binder against the payload slot, and checks
the body with that one additional local name. It produces typed Boolean
expressions. The [typed core](../lean/Shikaku/Core.lean) needs no enum
type: by this point all payload accesses are ordinary scalar loads.
Compare Lean's [certified type checker][checker] and [typed interpreter][interp].

## Lowering one match to Shikaku v0.2 bytecode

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

The [Rust checks](../rust/tests/caveat.rs) compare the compiler output
to a 24-byte program and exercise these cases. Its peak stack depth is
four. Budget 9 fails even for a read.

For three or more cases, the compiler combines the first two masked
answers with OR before evaluating the third. Each further arm needs
only one accumulated answer on the stack. A word selector still costs
three instructions per equality, one AND per arm, one OR between arms,
and four instructions for the outer range check including its AND.
With one load per body, `n` cases cost `6*n + 3` instructions.
170 cases fit in 1,023 instructions. The next case would exceed the
[1,024-instruction limit](GRAMMAR.md#validation-and-budget).

### Replay the proof and run the example

From `lean/` with the pinned toolchain:

```sh
lake build
lake env lean --run Main.lean compile ../examples/caveat.shk ../caveat.shkc
lake env lean --run Main.lean inspect ../caveat.shkc
lake env lean --run Check.lean
```

From `rust/`, check the emitted file and try the deadline at time 99:

```sh
SHIKAKU_CAVEAT_FILE=../caveat.shkc cargo test --locked --test caveat
cargo run --locked --example eval -- ../caveat.shkc --flags false,false --words 99,100 --budget 10
```

The second command prints `allow`. Change 99 to 100 and it prints `deny`.

- [`Surface.select_correct`](../lean/Shikaku/Surface/Selector.lean) proves
  that a representable list of bodies and a valid selector give exactly
  the selected body's answer. `select_padding` transfers this to assembled
  bytecode: with complete tables and sufficient budget, changing the
  other arms' answers cannot affect the result. `guardPolicy_rejects`
  covers an invalid ordinal when its range guard is present.
- [`CaveatExample.checked`](../lean/Shikaku/Caveat.lean) proves
  the decision for the pinned 24 bytes at budget 10 for every caveat,
  request, and choice of inactive inputs. `CaveatExample.assembled`
  connects the two-arm selector to those exact bytes.
- [`Check.lean`](../lean/Check.lean) compares source, reordered variants,
  reordered arms, and a handwritten core expression to the same bytes.
  It tests resolution and slot assignments. These steps and the Rust
  host adapter are outside the [general Lean theorems](AUDIT.md).

## Proofbuf: one field selects one variant

The [test host](../rust/tests/caveat.rs) implements a proposed profile
for these two cases only. Use a message containing exactly one field.
Give each variant an explicit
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

To try an upgrade, add `ForJob(id)` at critical tag 2 and give it a slot
in the entry. [The compiler test](../lean/Check.lean) checks that
recompiling the old match reports `missing variants: ForJob`. The old
host rejects unknown tags **before** evaluation, even under negation.
A future decoder for the extended profile must still recognize both
old messages. The VM itself never parses wire tags.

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
default. Sharing fields around the choice is useful. Shikaku currently
takes separate parameters. [Records can nest](GENERICS.md), but an enum
field such as `caveat` in `struct Rule { caveat: Caveat, issuer: IssuerId }`
is still future work.

Adopt the distinction between an unknown discriminant and a known
case, illustrated in the Cap'n Proto [C++ guide][cap-cpp] and
[Rust API][cap-unknown]. Compare Protobuf's [open and closed
enums][proto-enum] and its [last-member rule for `oneof`][proto-oneof].
A restriction must never depend on which of two competing fields was last.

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
