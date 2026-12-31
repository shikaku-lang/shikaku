# Compiling two procedures from one credential rule

A *mode* says which arguments the caller supplies and which a
procedure must produce on success. Changing the mode can give us
two ways to use the same rule.

**Design sketch.** The [Shikaku v0.2 frontend](GRAMMAR.md) compiles
Boolean predicates with all inputs supplied. There is no credential
codec, cryptographic primitive, or mode checker in the current VM.

## Which argument are we missing?

In our example, the *body* of a credential contains an identifier and
a bounded list of restrictions the service can check for itself,
called [first-party caveats](ENUMS.md). An issuer knows the body and
needs to produce authenticated bytes. A verifier receives those bytes
and needs to recover the body. In both cases the host supplies the
key and the facts about the request.

Given all four arguments, one rule can ask whether the bytes
authenticate that body and the request meets every restriction.
Each procedure fills in one missing argument. Its result is a
[witness](WITNESSES.md) we can check with that rule.

## What Mercury contributes

A [type](TYPES.md) tells us what a value can be. To describe when
that value becomes available, we can borrow two modes from Mercury. In
[Mercury section 4.1][insts], `in` takes a fully known value to a fully
known value (`ground >> ground`); `out` takes an unbound variable to a
fully known value (`free >> ground`). Mercury can also describe partially
known structures. Whole arguments would suffice here.

[Section 6.1][det] gives three procedures for one relation between two
lists and their concatenation:

| Mode of `append(left, right, whole)` | Solutions on normal return | Example |
| --- | --- | --- |
| `in, in, out` | `det`: exactly one | Join two lists. |
| `in, in, in` | `semidet`: zero or one | Check a proposed concatenation. |
| `out, out, in` | `multi`: one or more | Enumerate every split, including the empty prefixes and suffixes. |

For Shikaku, start with only `det` and `semidet`. Neither annotation
proves termination. Keep bounded inputs, acyclic predicate calls, and
an execution budget. A failed condition is distinct from a machine
error such as budget exhaustion.

[Mercury checks each procedure separately][modes]. The compiler tracks
which variables are bound, selects a mode at each call, and may reorder
conjuncts to make the inputs available. If no ordering works, the mode
check fails at compile time.

The useful shortcut is an *implied mode*. If `p` produces
an output but the caller supplies a value `x`, the compiler can call
`p` with a fresh output `y`, then check `x = y`. In Shikaku the type
would determine the permitted comparison. For a tag, use a fixed-size,
constant-time comparison, not ordinary byte string equality.

## Start from the verifier

Adapt the chained MAC in [Macaroons, section IV and Figure 8][macaroons].
Fix a profile that defines the identifier and caveat encodings, tag
length, and size limits. This is an abstract example, not an
interoperable wire specification. Let `body` contain exactly the
identifier and the ordered list of caveats. A credential encodes this
body and its final tag. The host fixes the root key and a request
snapshot, including the action and trusted time.

Here is the complete rule in proposed Shikaku notation. The local
`tag` names one value shared by two requirements. Neither occurrence
assigns to it.

```text
predicate valid(key: RootKey, facts: Facts, body: Body, bytes: Bytes) {
    exists tag: Tag;
    require wire(bytes, body, tag);
    require chain(key, body, tag);
    require satisfied(body.caveats, facts);
}

mode valid(in, in, out, in) is semidet;  // verify, returning the body
mode valid(in, in, in, out) is semidet;  // issue for these facts
```

To compile both procedures, the compiler needs the following modes
for the relations used in the rule. A library could define `chain`
as a bounded fold over a primitive HMAC operation.

| Relation | Supported mode | Operation |
| --- | --- | --- |
| `wire(bytes, body, tag)` | `in, out, out` | Recognize the complete document and return its fields. |
| | `out, in, in` | Encode a body and tag, or fail if unrepresentable. |
| `chain(key, body, tag)` | `in, in, out` | Produce the final tag. |
| | `in, in, in` | Implied check against the supplied tag. |
| `satisfied(caveats, facts)` | `in, in` | Check every restriction. |

`wire` needs two implementations. A decoder alone does not tell us how
to construct a document. A Proofbuf schema could generate both. On the
read path, require full recognition before processing: consume the whole
input, enforce bounds and critical-field rules, and reject unsupported
caveats. No callback may act on a partially decoded document. For this
example, require one canonical encoding of the entire body and tag,
with no ignored fields. Otherwise one pair could have several encodings
and the logical relation might not be `semidet` in the issuing direction.

## Schedule the requirements at compile time

For each requested mode, mark the inputs as known. Select a producer
for each missing value from the declared modes, then order operations
so that each runs after its inputs are available. Retain every remaining
check. Reject unresolved choices, missing producers, and dependency
cycles instead of searching at runtime. This is a restricted version of
the producer selection and scheduling described by [Overton, Somogyi,
and Stuckey][analysis]. It applies to these pure conjuncts, not to
arbitrary Boolean expressions or to already compiled v0.2 bytecode.

The decisive variable is `tag`. In verification, only `wire` can supply
`body`. It supplies `tag` at the same time, so `chain` becomes a check.
In issuance, `body` is known but `bytes` is missing. Now `wire` needs a
tag before it can run. The same `chain` call becomes the producer.

| Step | Verify: given `key, facts, bytes` | Issue: given `key, facts, body` |
| --- | --- | --- |
| 1 | Recognize `bytes` to obtain `body, tag`. | Validate the requested body and check its caveats. |
| 2 | Compute the chain and check the supplied tag. | Compute the chain to obtain `tag`. |
| 3 | Check the caveats against `facts`. | Encode `body, tag` to obtain `bytes`. |
| Success | Return `body`. | Return `bytes`. |

Only a successful procedure releases its output. The host must separately
authorize the requested issuance. Never infer a key, a request fact, or a
weaker set of restrictions. A requested mode with no source for `key`
is a compile-time error. An expired credential is a runtime rejection.

### Example: read access before time 100

Take the ordered caveats `read_only` and `expires_at(100)`. The
[enum example](ENUMS.md) shows how to check each caveat. Both must
hold, and their order matters when computing the tag.

Let `id_bytes` and `caveat_bytes` denote the profile's exact MAC inputs.
The latter includes all authenticated caveat framing. Each step uses
the previous tag as its key:

```text
t0 = HMAC(root, id_bytes(body.id))
t1 = HMAC(t0, caveat_bytes(read_only))
t2 = HMAC(t1, caveat_bytes(expires_at(100)))
```

For a read at time 99, issuance produces a document containing the
body and `t2`. The intermediate tags stay private. A write or a read at
time 100 fails the checks before issuance computes any tag. With no
caveats the final tag is `t0`. In general, a successful issuance costs
one HMAC for the identifier plus one per caveat, with no second pass.

Attenuation is a different operation. A holder with the final tag can
append a first-party caveat by using that tag as the key for one more
step. The holder does not need the root key. The issuer described above
starts from the root key and processes the entire list.

## What a proof would have to establish

Let `issue` and `verify` denote the two generated procedures. For a
fixed profile, sufficient budgets, and the same key and fact snapshot:

```text
issue(key, facts, requested) = ok(bytes)
    implies verify(key, facts, bytes) = ok(requested)
```

Returning the exact requested body rules out a compiler that silently
drops a caveat to obtain an acceptable credential. This statement is
about the specified request. A later request needs a fresh decision.

If the request leaves the role or lifetime open, the issuer must
[choose a grant](LEAST_AUTHORITY.md) before encoding its body.

Three local arguments explain why this can work without running the
verifier during issuance:

1. Successful encoding followed by full recognition recovers the same
   body and tag. This is a law of the codec.
2. The deterministic chain starts from the same identifier and uses
   the same encoded caveats in the same order. Induction over the list
   gives the same final tag, which passes the tag comparison.
3. The issuer checked the same pure restrictions against the same
   snapshot. Changing their schedule preserves successful results.

The compiler would still have to prove that it composes these operations
correctly. For distinct implementations, Mercury allows a
[programmer promise of equivalence][different]. Shikaku could require
the narrower construction-implies-acceptance law above, documenting any
assumptions about native primitives. A constructor need only produce
one acceptable representation, even when others exist.

The same distinction matters for public keys. A signing operation needs
a separately supplied signing key corresponding to the verifying key.
The relevant law is that its output verifies, not that recomputing the
signature yields identical bytes. An issuer cannot invent a third-party
discharge. To prove full acceptance it needs the required evidence.
Issuing a credential with obligations still outstanding has a weaker
postcondition. An IdP signature would be a separate design from the
paper's bound MAC-based discharges.

[insts]: https://mercurylang.org/information/doc-release/mercury_ref/Insts-modes-and-mode-definitions.html
[det]: https://www.mercurylang.org/information/doc-release/mercury_ref/Determinism-categories.html
[modes]: https://mercurylang.org/information/doc-release/mercury_ref/Predicate-and-function-mode-declarations.html
[analysis]: https://mercurylang.org/documentation/papers/ppdp02_mode.pdf#page=33
[different]: https://www.mercurylang.org/information/doc-release/mercury_ref/Different-clauses-for-different-modes.html
[macaroons]: https://theory.stanford.edu/~ataly/Papers/macaroons.pdf#page=7
