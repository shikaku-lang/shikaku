# Byte arrays and bounded slices

**Design proposal.** All Shikaku syntax below is illustrative. The
[current language](GRAMMAR.md) has opaque 16-byte identifiers, but no
general byte string, constant parameter, or slice operation.

A verifier expects a 32-byte public fingerprint. The caller supplies
a candidate of up to 64 bytes. If the first 32 bytes match but there
is a 33rd byte, the answer must be false.

```rust
struct FingerprintCheck<const N: nat> {
    expected: [u8; 32],
    candidate: [u8; 0..=N],
}

predicate matches(f: FingerprintCheck<64>) {
    require bytes_equal(f.candidate, f.expected);
}
```

The host chooses the trusted fingerprint. The candidate is untrusted.
`bytes_equal` compares the **whole** values: the lengths must agree
and every corresponding byte must agree. Matching a fingerprint
alone does not authenticate the object it names.

Both fields could come from borrowed Rust slices. The host need not
copy a fingerprint into an array or pad a candidate to 64 bytes. The
distinction is what the verifier knows about the lengths.

## What a length proves

Let `b` be a finite sequence of bytes, `n = len(b)` its actual length,
and `N` a natural number fixed when the entry is specialized. A
**refinement** restricts the values of an existing type by a predicate.
Here the predicate concerns only the length of that same value.

| Proposed type | Condition on the value | Example |
| --- | --- | --- |
| `[u8; N]` | `n = N` | A tag of exactly 32 bytes |
| `[u8; 0..=N]` | `0 <= n <= N` | A payload of at most 4,096 bytes |

The range is over lengths, not byte values or positions. Following
[Rust's range notation][ranges], `0..N` excludes `N`. Reserve that
spelling; do not silently give it an inclusive meaning. At `N = 0`,
both proposed types admit exactly the empty string. A present empty
string is different from a missing input.

The distinction is visible even with a single candidate. Suppose every
byte present agrees with the corresponding expected byte up to byte 32.

| Candidate length | Admitted? | Equal to expected? | Can take a 32-byte prefix? |
| ---: | --- | --- | --- |
| 0 | Yes | No | No |
| 31 | Yes | No | No |
| 32 | Yes | Yes | Yes, nothing left |
| 33 | Yes | No | Yes, one byte left |
| 64 | Yes | No | Yes, 32 bytes left |
| 65 | No | No evaluation | No evaluation |

Use an exact input for a host obligation. Use a bounded one when a
wrong length is a case the policy should decide. For example, supplying
a 31-byte **expected** fingerprint violates the invocation's contract.
A 31-byte **candidate** satisfies its contract and fails the comparison.

### Constant parameters and runtime lengths

Consider two fields of type `[u8; 0..=N]`. One can contain 12 bytes
and the other 40 when `N = 64`. They share an upper bound, not an
actual length. In a proof, give them distinct lengths `n1` and `n2`
with `n1 <= N` and `n2 <= N`. Neither fact implies `n1 = n2`.

Use the [existing rules for generic calls](GRAMMAR.md#generic-declarations)
as a starting point:

- Distinguish type arguments from natural number arguments. Begin with
  decimal constants and names of enclosing constant parameters. Check
  size and expansion limits before building specialized types.
- Infer a helper's `N` by matching declared shapes. An argument of
  type `FingerprintCheck<64>` fixes `N = 64`, even for an empty candidate.
  Reject inconsistent or unresolved arguments. The entry stays concrete.
- Keep records nominal and invariant. Equal layouts do not make two
  records interchangeable. In particular, no byte string becomes an
  [identifier](TYPES.md#source-types-and-representations) by having 16 bytes.

Only byte sequences are in scope. This proposal needs neither a general
array type nor arbitrary policy expressions in types. It introduces no
implicit casts, recursive types, or user-supplied proofs.

In particular, the checker only has to reason about equality and order
between lengths and constants, plus the linear bounds on selections
below. It need not execute a policy to compare types. Reject a use
whose required bound cannot be established. Do not turn an unresolved
proof obligation into a runtime denial.

## Introducing and using a refinement

There are three ways to learn a length fact. Keep the evidence tied to
the value, so a check on one buffer cannot justify a read from another.

1. **Admission.** Check a borrowed input against its declared length
   before execution. The fact holds for the lifetime of this immutable
   snapshot. Check again on the next invocation.
2. **Static implication.** A primitive accepting at most 64 bytes can
   safely inspect any 32-byte array. More generally, an exact length
   `K` or a bound `K` implies a bound `N` if `K <= N`. Prove that
   side condition at specialization. This is a rule for accepting
   operands, not a way to change a generic argument or invent a length.
3. **Checked selection.** Starting from at most 64 bytes, a successful
   whole-value check for 32 establishes exactly 32. A successful
   selection of 32 bytes establishes that fact about the selected
   view only. Neither operation changes the input.

For the last case, the two contracts differ by a single comparison.
Here `K` is an exact length in bytes. These are specifications, not
additional surface syntax:

| Operation | Succeeds when | Evidence on success |
| --- | --- | --- |
| Refine the entire value to `K` | `n = K` | Same bytes, exact length `K` |
| Split off a prefix of `K` | `K <= n` | First `K` bytes and the remaining `n - K` bytes, in order |

On failure **no refined view exists**. Returning an empty view would
confuse failure with a valid zero-length result. Returning a padded
view would invent bytes. Rust illustrates the distinction with
[borrowed array conversion][array] and [`split_first_chunk`][chunk].

### Prove bounds against the view

Suppose a payload has length 12, with a declared maximum of 4,096.
Let `o` be an offset from the start of the payload and `k` the number
of bytes requested. Both are nonnegative byte counts. A valid view
occupies the half-open interval from `o` to `o + k`. Its end may equal
the payload length, so the mathematical condition is:

```text
o + k <= n
```

This is the quota relation from the [arithmetic proposal][arithmetic].
If `o > n`, no nonnegative count can fit. Otherwise subtraction is
exact and the requirement becomes `k <= n - o`. A total implementation
can therefore check without forming a potentially overflowing sum:

```text
if o <= n then k <= n - o else false
```

Only after success may the implementation form a view. For every
position `i < k`, the byte at position `i` in the result is the
original byte at `o + i`. Indeed, `o + i < o + k <= n`.
Check representability before converting counts to host indices.

| Offset | Count | Result for 12 bytes |
| ---: | ---: | --- |
| 10 | 2 | The last two bytes |
| 10 | 3 | Outside the input, even though 13 is below 4,096 |
| 12 | 0 | Valid empty view at the end |
| 12 | 1 | No byte at the end |
| 13 | 0 | Even an empty view cannot start here |

A second selection must fit the **first view**, not the original buffer.
For example, select four bytes at offset 2. Selecting a byte at offset
4 of that view must fail, even though byte 6 of the original exists.
A view must not expose neighboring bytes through its backing storage.

### Why a separate length check is insufficient

Suppose a primitive named `accepts_exact_32` needs exactly 32 bytes.
It is tempting to establish that length in an earlier requirement:

```rust
// Intentionally invalid: the first requirement does not guard the second.
require len(f.candidate) == 32;
require accepts_exact_32(f.candidate);
```

Today the VM evaluates [both operands](GRAMMAR.md#inputs-and-evaluation)
and [every match arm](ENUMS.md).
The second operation would also execute on a 31-byte candidate.
A successful comparison in one place cannot discharge a precondition
at a different execution point.

Start with total Boolean operations like `bytes_equal`. They handle
every admitted length and never expose a partial result. For a later
operation that needs an exact argument, either fuse the check and use
inside one total primitive or provide a checked binding whose success
path alone can use the view. Prove this about emitted code as well as
source. A new spelling for an eager match would not suffice.

Keep a failed comparison separate from a failed recognition step.
Negating equality legitimately accepts unequal values. Negating a
policy must never make a malformed credential recognizable. If a
protocol requires a valid document, establish [full recognition](MODES.md#start-from-the-verifier)
before passing fields to the policy, outside its negations and
alternatives. A valid prefix says nothing about an unconsumed suffix.
An encoded length is a claim to check against the bytes, never the
source of a view's extent. The format also determines which original
bytes are authenticated. Length proves neither origin nor authority.

## Caller-supplied slices

**Borrow dynamically sized inputs from the start. Defer a bare
`[u8]` type in Shikaku.** These decisions are independent.

A Rust host could supply an immutable [`&[u8]`][slice] for either
field in the example. Admission reads the length of the actual view,
checks it against the contract, and retains that same view until the
decision finishes. A successful bound check on 33 bytes does not
allocate 64 bytes. No padding is visible. An oversized input is rejected
before evaluation, never truncated to make it fit.

A caller with a much larger buffer can supply a narrow view if that
view really is the intended input. The policy then says nothing about
the rest of the buffer. In particular, selecting the first 32 bytes
on the host to make a *whole credential* pass an exact-length check
would change the question being authorized.

### What could an open length mean later?

A bare `[u8]` at an entry could mean a **finite, already available**
input whose maximum is absent from the source. It would not denote an
infinite sequence, an input stream, or permission to allocate. The
embedding would still impose a limit. A shared deployment would have
to agree on that limit to get the same admission behavior.

Compare three ways to use an input of actual length `n`:

| Operation | Work the validator must bound |
| --- | --- |
| Read the supplied length | Read a descriptor, without traversing the input. |
| Compare a window with a known `K`-byte value | Bounds check plus at most `K` byte pairs, independent of `n`. |
| Hash or recognize the entire input | Work may grow with `n`; a fixed descriptor size is insufficient. |

The first two operations can have a constant work bound even without a
source maximum. A whole-input operation needs a checked cost rule.
For example, if an operation takes at most `a + b * n` work units,
the validator must obtain the constants from its trusted definition.
It can use `a + b * N` for a bounded field, or evaluate the same
formula at an admitted `n` **before execution**. This is a static
formula with a per-invocation bound. It cannot depend on first running
the operation to discover `n`. Reject overflow and insufficient budget.

Until there is a use case that needs this distinction, keep the
public types bounded. A future entry-only form should not escape
into stored schemas or implicitly become a bounded field. A caller's
memory limit is not a portable maximum for a Proofbuf document.

## What the VM would have to check

The [v0.1 interpreter](../rust/src/lib.rs) has flags, words, and
identifiers. Passing a word containing a claimed length is no substitute
for binding a byte string. General byte operations would need a new
input representation and executable semantics. This proposal assigns
no wire tags, opcodes, or public Rust API.

- **Validation:** recover each loaded slot's length contract from the
  program and the host's accepted input layout. Reject incompatible uses.
  Check the stack effects and a conservative cost for each operation
  even for hand-written bytecode. Do not allocate a dummy array of size
  `N` to validate a load. A length descriptor suffices.
- **Preparation:** check all required slots against the same immutable
  snapshot and the host's limits. A smaller maximum claimed in bytecode
  must also be enforced on the actual input. Reserve the required
  workspace and budget. A failed check supplies no authorization result.
- **Execution:** keep the VM `no_std` and allocation-free. A checked
  borrowed view needs only a fixed-size descriptor, independent of byte
  count. A view of a temporary keeps its backing storage live. Account
  for live storage, primitive scratch, and operand slots separately.
  Native stack usage remains a property of the compiled implementation.

For the fingerprint check, compare lengths first. If they differ, the
answer is false. If they agree, the candidate is exactly 32 bytes, so
at most 32 byte pairs need comparison. The bound is 32 even with a
candidate maximum of 64. This example compares **public** values.
A work bound is not a constant-time guarantee. Secret comparisons and
disclosure of lengths require separate contracts.

The existing [validation proof](../lean/Shikaku/Validation.lean)
uses representative values to predict success on total inputs. Testing
one empty slice would miss the worst cost of operations on longer
inputs. Preserve shape independence, but prove bounds for **every**
length admitted by each descriptor. Keep validation itself bounded
when faced with oversized constants or malformed bytecode.

The target for Lean is a statement about **all** accepted inputs.
If validation derives bounds for a program and preparation accepts
the caller's snapshot and resources, every byte read must lie within
its current view, execution must stay within those bounds, and the
program must return a Boolean. For compiler output, separately prove
that this Boolean agrees with the sequence specification. Neither
theorem by itself proves the Rust implementation correct.

## Suggested implementation order

1. **Model the lengths in Lean.** Use a byte sequence with evidence
   that its length equals or is at most a natural number. Prove weakening
   preserves the bytes, whole-value narrowing succeeds exactly at the
   requested length, and splitting followed by concatenation recovers
   the input. Prove the guarded window test and the nested-view law.
2. **Check declarations.** Start with concrete lengths, then infer
   constants structurally. Reject mixed nominal types, inconsistent
   parameters, and sizes beyond implementation limits. Include
   `N = 0` and two different actual lengths with one shared bound.
3. **Run one complete predicate.** Introduce the fingerprint example
   with named syntax, explicit entry bindings, bytecode validation,
   and a borrowed Rust implementation together. Compare the answers
   with whole-sequence equality. Test one differing byte, a trailing
   byte, a missing slot, and all lengths in the table. Check the
   32-pair bound, and test a budget just below the requirement.
4. **Extend only with evidence.** Before exposing selected views, prove
   that an inactive arm, a negated predicate, or a second selection
   cannot use an invalid view. Test offsets near the largest supported
   word, insufficient scratch, and underreported cost. Require each
   backend to preserve the contract or reject the feature explicitly.

## Prior art

- [Dependent ML][dml], section 2.4, contrasts reversing a list of
  length `n` with filtering it to some length no greater than `n`.
- [Flux's `dot_k` example][flux] relates a runtime prefix length to
  a Rust constant parameter. Matching array types alone do not imply
  that the requested prefix fits.
- [Low* buffers][low] relate a machine length to the logical length
  used in proofs. Rust slices let the embedding keep both together.
- [EverParse 3d][everparse] distinguishes recognizing a prefix from
  consuming the supplied document with `--complete_wrappers`.

[arithmetic]: https://github.com/shikaku-lang/shikaku/pull/24
[ranges]: https://doc.rust-lang.org/reference/expressions/range-expr.html
[array]: https://doc.rust-lang.org/core/primitive.array.html
[chunk]: https://doc.rust-lang.org/core/primitive.slice.html#method.split_first_chunk
[slice]: https://doc.rust-lang.org/reference/types/slice.html
[dml]: https://www.cs.cmu.edu/~fp/papers/pldi98dml.pdf
[flux]: https://flux-rs.github.io/flux/tutorial/06-consts.html
[low]: https://fstarlang.github.io/lowstar/html/LowStar.html
[everparse]: https://project-everest.github.io/everparse/3d.html
