# RFC 0002: Byte arrays and bounded slices

- Feature name: `bounded_byte_inputs`
- Start date: 2026-12-24
- Status: Accepted
- RFC PR: [#32](https://github.com/shikaku-lang/shikaku/pull/32)
- Original design proposal: [#25](https://github.com/shikaku-lang/shikaku/pull/25)
- Tracking issue: [#33](https://github.com/shikaku-lang/shikaku/issues/33)

## Summary

Let a policy declare how many bytes its caller may supply. Check that
contract **before** evaluating the predicate. Give the predicate two
total operations on the admitted bytes: length and whole-value equality.

A verifier expects a 32-byte public fingerprint. The caller supplies
a candidate of up to 64 bytes. If the first 32 bytes match but there
is a 33rd byte, the answer must be false. The examples below use the
accepted syntax. The compiler now emits [marker `02` bytecode](../docs/GRAMMAR.md#byte-contracts)
for both examples. The [Rust VM](../rust/README.md#borrowed-byte-inputs)
executes them. Track remaining verification and backend work in
[#33](https://github.com/shikaku-lang/shikaku/issues/33).

```rust
struct FingerprintCheck<const N: nat> {
    expected: [u8; 32],
    candidate: [u8; 0..=N],
}

predicate matches(f: FingerprintCheck<64>) {
    require bytes_equal(f.candidate, f.expected);
}

entry matches {
    f.expected = bytes:0;
    f.candidate = bytes:1;
}
```

The host chooses the trusted fingerprint. The candidate is untrusted.
`bytes_equal` compares the **whole** values: the lengths must agree
and every corresponding byte must agree. Matching a fingerprint
alone does not authenticate the object it names.

Both fields could come from borrowed Rust slices. The host need not
copy a fingerprint into an array or pad a candidate to 64 bytes. The
distinction is what the verifier knows about the lengths.

A 65-byte candidate prevents the policy from running. If it merely
made `matches` false, `!matches(f)` would accept an oversized input.

## Motivation

A policy can already compare two [16-byte identifiers](../docs/TYPES.md#source-types-and-representations).
A 32-byte fingerprint is one value, though, and a candidate may be
shorter or longer. Splitting it into words requires all hosts to agree
on how to pack the last word, how to handle padding, and where the
actual length comes from. An extra word claiming "32" cannot establish
that a buffer actually contains 32 bytes.

A second example is an upload. A request can declare that a window
of 10 bytes starting at offset 2 belongs to a payload of at most
4,096 bytes. It fits a 12-byte payload, but not an 11-byte one.
The [quota comparison](../docs/ARITHMETIC.md#compare-a-proposed-state-change)
already answers the arithmetic question. It needs the length of the
**same bytes** the caller supplied.

## Guide-level explanation

### Which lengths can the policy see?

Let `b` be a finite sequence of bytes, `n = len(b)` its actual length,
and `N` a natural number fixed when the entry is specialized. A
**refinement** restricts the values of an existing type by a predicate.
Here the predicate concerns only the length of that same value.

| Type | Condition on the value | Example |
| --- | --- | --- |
| `[u8; N]` | `n = N` | A tag of exactly 32 bytes |
| `[u8; 0..=N]` | `0 <= n <= N` | A payload of at most 4,096 bytes |

The range is over lengths, not byte values or positions. Following
[Rust's range notation][ranges], `0..N` excludes `N`. Reserve that
spelling; do not silently give it an inclusive meaning. At `N = 0`,
both types admit exactly the empty string. A present empty
string is different from a missing input.

Assume the expected fingerprint has 32 bytes. Let the first 32 bytes
of a longer candidate match it. The last column shows why the length
contract cannot be just another conjunct inside `matches`.

| Candidate | Admission | `matches(f)` | `!matches(f)` |
| --- | --- | --- | --- |
| Missing slot | Error | No decision | No decision |
| Present, 0 or 31 bytes | Pass | False | True |
| 32 bytes, all equal | Pass | True | False |
| 32 bytes, one different | Pass | False | True |
| 33 or 64 bytes, matching prefix | Pass | False | True |
| 65 bytes, matching prefix | Error | No decision | No decision |

Use an exact input for a host obligation. Use a bounded one when a
wrong length is a case the policy should decide. For example, supplying
a 31-byte **expected** fingerprint violates the invocation's contract.
A 31-byte **candidate** satisfies its contract and fails the comparison.

If a protocol considers a 31-byte candidate malformed, declare an
exact input or reject it during recognition. The host must lend the
whole candidate. Passing only the first 32 bytes of a longer input
would discard the very evidence the comparison needs.

### Ask about the actual payload

```rust
struct Upload<const N: nat> {
    payload: [u8; 0..=N],
    offset: u64,
    count: u64,
}

predicate fits(upl: Upload<4096>) {
    require upl.offset + upl.count <= len(upl.payload);
}

entry fits {
    upl.payload = bytes:0;
    upl.offset = word:0;
    upl.count = word:1;
}
```

Here `len` reads the borrowed view's length. Nothing in `fits` reads a
payload byte. The result describes a window; it does not create one.

Suppose a payload has length 12, with a declared maximum of 4,096.
Let `o` be an offset from the start of the payload and `k` the number
of bytes requested. Both are nonnegative byte counts. A valid view
occupies the half-open interval from `o` to `o + k`. Its end may equal
the payload length, so the mathematical condition is:

```text
o + k <= n
```

This is the quota relation from the [arithmetic guide][arithmetic].
If `o > n`, no nonnegative count can fit. Otherwise subtraction is
exact and the requirement becomes `k <= n - o`. A total implementation
can therefore check without forming a potentially overflowing sum:

```text
if o <= n then k <= n - o else false
```

For every `i < k`, byte `i` in the window corresponds to byte
`o + i` in the input because `o + i < o + k <= n`.
Check representability before converting counts to host indices.

| Offset | Count | Result for 12 bytes |
| ---: | ---: | --- |
| 10 | 2 | The last two bytes |
| 10 | 3 | Outside the input, even though 13 is below 4,096 |
| 12 | 0 | Valid empty view at the end |
| 12 | 1 | No byte at the end |
| 13 | 0 | Even an empty view cannot start here |

### A length test is not a binding

Consider a helper that expects an exact field. This fragment is
intentionally ill-typed:

```rust
struct Sample<T> { value: T }

predicate nonempty(s: Sample<[u8; 32]>) {
    require 0 < len(s.value);
}

predicate check(s: Sample<[u8; 0..=64]>) {
    require len(s.value) == 32;
    require nonempty(s); // Error: different Sample arguments.
}
```

The two requirements form a conjunction. Shikaku evaluates
[both operands](../docs/GRAMMAR.md#inputs-and-evaluation) and
[every match arm](../docs/ENUMS.md). The first test does not make
the second call well-typed: its formal parameter still requires
exactly 32 bytes. The helper happens to read only the length, but
checking a call cannot depend on inspecting its body. In this
example the length test alone suffices.

## Reference-level explanation

### Types and substitution

Extend the [named grammar](../docs/GRAMMAR.md#named-policies) with
two byte types. The following rules describe additions, not the
entire grammar:

```text
byteType = "[", octet, ";", [ "0", "..=" ], bound, "]" ;
octet    = "u8" | "uint", "<", "8", ">" ;
bound    = literal | name ;
```

- Treat `..=` as one token. A byte type is a record leaf or type
  argument. Its element is always `u8` (equivalently `uint<8>`). This
  RFC excludes general arrays, byte literals, indexing, byte
  wrappers, and byte enum payloads. Reserve `[u8; 0..N]` and bare `[u8]`.
- Reuse [RFC 0001](0001-unsigned-integers.md) and the existing
  [constant parameters](../docs/GENERICS.md#constant-parameters).
  A length is a decimal natural fitting a `u64` or an enclosing
  `const N: nat`. No arithmetic in bounds. A payload of 4,096 bytes
  is legal. The constraint `1 <= N <= 64` applies to `uint<N>`, not to
  the number of elements in `[u8; N]`. If one parameter serves both
  roles, enforce both constraints, even in unused declarations.
- Match the constructor (exact or bounded) and the declared argument
  structurally. Infer a helper's `N` from `FingerprintCheck<64>` as
  64 even for an empty candidate. Reject inconsistent or unresolved
  substitutions. Check generic bodies before specializing. Count a
  byte type as one leaf regardless of `N`; never expand it into `N`
  scalar inputs. Retain the [existing expansion limits](../docs/GRAMMAR.md#generic-declarations).
- Keep record arguments invariant. Exact and bounded forms remain
  distinct types even at zero. A length of 16 does not turn bytes
  into an `id` or a nominal wrapper such as `JobId`. No implicit
  coercion or change to existing equality.

Consider two fields of type `[u8; 0..=N]`. One can contain 12 bytes
and the other 40 when `N = 64`. They share an upper bound, not an
actual length. In a proof, give them distinct lengths `n1` and `n2`
with `n1 <= N` and `n2 <= N`. Neither fact implies `n1 = n2`.

### Operations

Let `x` and `y` be field paths whose resolved types are either byte
form. Their bounds need not agree. These are the only ways to inspect
a byte value in this RFC:

| Expression | Type | Meaning |
| --- | --- | --- |
| `len(x)` | `u64` | Actual length of this view in bytes |
| `bytes_equal(x, y)` | `bool` | Equal lengths and equal bytes at every position |

Allow `len(x)` on either side of a binary comparison and in any of
the three term positions of a sum comparison. Treat it as a plain
unsigned word under the [integer rules](../docs/GRAMMAR.md#named-policies).
Do not extend chains, bit tests, or `within`. A length that exceeds
its field's declared maximum never reaches this step.
Even if a compiler folds an exact length to a literal, it must retain
the input contract.

Allow `bytes_equal` wherever a bit test can occur, including under
`!`. Accept a trailing comma in either built-in, as in a bit test.
Equality compares the whole sequence, with no implicit padding, prefix
comparison, or conversion to words. Two present empty sequences are
equal. Different declared bounds do not make two sequences unequal.
A byte field alone is not a Boolean.

Recognize `bytes` contextually in an entry binding and `len` and
`bytes_equal` in these field operations. Calls taking whole record or
enum parameters still resolve to user predicates. An unconstrained
type parameter does not support byte operations.

### Bind the contract to the program

Add a fourth input table. Each byte leaf has a distinct `bytes:i`
binding, indexed from 0 through 255 independently of the other tables.
Each slot has a single contract: **exactly** or **at most** `N` bytes.
The compiler must include every bound byte slot in the program, even
when a field is unused. Several references to a field share its slot.

The contract must be recoverable from validated bytecode without the
source. The host chooses which policy to trust, which inputs it may
read, and what each slot means. If the host imposes its own length
limits, enforce those too. A program cannot enlarge the host's view
or ask for additional data by declaring a bigger maximum.

For the running example the validator must recover this information:

| Slot | Contract | If absent | If present with length 33 |
| --- | --- | --- | --- |
| `bytes:0` | Exactly 32 | Error | Error |
| `bytes:1` | At most 64 | Error | Admitted |

A dense table needs one more element than the largest declared index.
Gaps have no contract, are never loaded, and can hold empty views.
Do not confuse a missing table element with one whose length is zero.

### Validation, preparation, and execution

1. **Validate once, without facts.** Reject duplicate contracts, unknown
   forms, invalid sizes, undeclared loads, and bad stack shapes. Retain
   the present limits of 1,024 instructions and 32 live operands. Check
   the cost of every operation, including every eager arm, for arbitrary
   bytecode. Bound validation itself: at most 256 contracts, no scanning
   of caller data, and no allocation proportional to a declared length.
2. **Prepare each invocation.** Check the instruction and byte-pair
   budgets, then coverage of all four tables, then the length of each
   declared view against its contract. Do all three checks before
   evaluating any instruction. A budget error takes
   precedence over a missing slot, which takes precedence over a length
   error. If any check fails, return an error and no Boolean. Never
   truncate, pad, or substitute a default.
3. **Execute on the same immutable snapshot.** A load pushes one
   reference to an admitted view. Length replaces one reference with
   one word. Equality consumes two references and pushes one flag.
   Keep inputs borrowed for the entire decision. Only a successful
   `true` result can authorize the requested action.

A Rust host can supply a table of [borrowed slices][slice]. A validated
slot index suffices as the stack representation while all bytes come
from inputs. Neither `N` nor the actual length determines how much
space a stack entry occupies. Keep the VM `no_std` and allocation-free.
There is no owned byte workspace here. Bound descriptor storage and
[native stack usage](../docs/ARITHMETIC.md#three-different-memory-bounds)
separately; a count of operand slots alone cannot establish either.

Why is a length violation an error when an [out-of-range integer](../docs/ARITHMETIC.md#narrow-inputs)
denies? An arbitrary `u64` is still a legal operand of every word
operation. For bytes, the validator uses a maximum to bound work
*inside* an operation. An outer Boolean check runs too late to enforce
that bound. A policy that needs to decide whether a candidate is
longer than 64 must admit a larger input and test its actual length.

### Charge for the bytes compared

The [v0.2 validator](../lean/Shikaku/Validation.lean) can use a
representative value to predict a stack effect. Two empty slices
would predict the right stack effect for equality but say nothing
about the worst case for two 4,096-byte inputs.

Keep the instruction budget. Add a separate limit in **byte pairs**
for programs using these operations. The validator computes an
upper bound from the declared contracts. It need not see the input,
read a byte, or trust an estimate from the compiler.

For one equality, let `A` and `B` be the maximum lengths of the
operands. Compare lengths first. If they differ, no content needs
comparison. If both lengths equal `n`, then `n <= A` and `n <= B`,
so `n <= min(A, B)`. Reserve `min(A, B)` pairs regardless of the
actual inputs, even for unequal exact lengths. Loads and length
queries consume instruction budget but compare no pairs.

```text
required_pairs = sum of min(A, B) over all emitted byte equalities
```

Compute the sum in the natural numbers. Reject totals above
`2^64 - 1` during validation on every target. Checked `u64` addition
implements this rule because every term is nonnegative. Include
repeated comparisons and inactive branches. Do not refund unused
work or count on early exit. Checking the contract table itself
inspects at most 256 descriptors outside the execution budgets.

| Example lowering | Instructions | Peak operands | Byte pairs reserved |
| --- | ---: | ---: | ---: |
| `matches`: two loads and equality | 3 | 2 | 32 |
| `fits`: two word loads, a byte load, length, and sum comparison | 5 | 3 | 0 |

These counts use the abstract operations above and exclude contract
metadata. In `matches`, a budget of 31 pairs fails even for an empty
candidate. A budget of 32 suffices for the comparison even though
the candidate can contain 64 bytes. Neither the pair count nor the
instruction count specifies native memory accesses, cycles, or timing.
This RFC concerns public data only. It provides no constant-time
guarantee for secret values or their lengths.

### Compatibility and implementation boundaries

Existing programs keep their encoding, meaning, input requirements,
and instruction cost. They require zero byte pairs. An implementation
must reject an unsupported byte program, never interpret the new
metadata as old instructions or omit it and return a Boolean.

One possible encoding is a versioned envelope with a bounded table
of slot contracts followed by the instruction stream. It can represent
unused fields and lets validation borrow the table instead of copying
256 descriptors onto the stack. An encoding proposal must specify
canonical order, size limits, decoding, and rejection of malformed
tables. Keep the [current size formula](../docs/GRAMMAR.md#validation-and-budget)
for existing programs; it does not include new metadata.

This RFC decides the input semantics and accounting rules. It assigns
no opcode numbers, wire tags, Rust signatures, or C layout. Resolve
those before shipping byte programs. In particular:

- A public field added to Rust's [`Facts`](../rust/src/lib.rs) would
  break callers that enumerate all fields. Consider a separate
  invocation API. Never silently extend a [C struct passed by value](../rust/FFI.md).
- Generated Rust must preserve admission errors. The current
  [Wasm calling convention](../docs/WASM.md#calling-convention) has no
  linear memory for borrowed byte buffers. A backend without a suitable
  interface must reject byte programs explicitly, including those with
  only unused byte slots. Keep existing scalar programs working.
- Keep the reference syntax and named frontend in sync. The compiler
  and VM must agree on the same slot contracts. The host still has to
  select a trusted program and bind the intended inputs.

### How to check the design

These are obligations for the implementation. The existing
[preparation theorem](../lean/Shikaku/Preparation.lean) covers three
tables and an instruction budget. It cannot establish a byte bound.

1. **Specify the values in Lean.** Use finite byte sequences with
   evidence that their length equals or is bounded by `N`. Prove that
   forgetting the evidence preserves every byte and the actual length.
   Prove that the two operations agree with ordinary sequence length
   and equality, independently of the choice of descriptor.
2. **Prove admission and execution for arbitrary validated bytecode.**
   Given a snapshot the host permits, preparation succeeds if and only
   if both budgets suffice, the tables cover the required slots, and
   every declared byte contract holds. For every admitted snapshot,
   all reads stay inside the supplied views, execution respects the
   derived operand, instruction, and pair bounds, and the run returns
   a Boolean. Quantify over all lengths, not just representative values.
3. **Check compilation separately.** For a well-typed entry, show the
   generated contracts agree with its bindings, including unused fields.
   On admitted inputs, show the emitted code agrees with the source
   predicate. Do not infer Rust equivalence from a Lean VM proof.
4. **Compare implementations.** Use a separate oracle that checks
   contracts, then compares entire sequences or sums in mathematical
   naturals. Compare the Lean evaluator, Rust VM, generated Rust, Wasm,
   and C interface where supported. Test explicit rejection elsewhere.
   Include new proofs in the [axiom audit and independent checker](../docs/AUDIT.md).

Use the tables above as boundary cases. In particular:

- Test zero-length exact and bounded inputs, a missing slot, one
  differing byte at each position, a matching prefix with a trailing
  byte, and a subview whose backing buffer has extra bytes. Exercise
  different actual lengths under one bound.
- Reject an out-of-contract input under a negated call, a true
  alternative, and an unused field. Reject invalid substitutions even
  in unused declarations. Check that `Upload<4096>` is legal and a
  `uint<4096>` field is not.
- Pin the program bytes, slot contracts, costs, and stack peaks. Try
  each positive budget exactly at the bound and one short. Include two
  equalities in separate eager arms, inconsistent tables, a forged
  smaller bound, and a missing contract. Two comparisons each charging
  `2^63` pairs must fail validation without allocating any input data.
  Reuse one validated program with different input snapshots.

## Drawbacks

Every invocation must check descriptors, including unused slots.
This can reject a request even if the body would ignore the field.
A fixed pair budget may reject a cheap invocation of an expensive
policy. The second budget also changes how hosts provision and test
programs. Backends must account for lifetimes and length failures
that a scalar-only interface cannot express.

## Rationale and alternatives

- **Leave it to the host.** For one comparison the host could supply
  a flag. That is the cheapest implementation. It makes each embedding
  responsible for deciding whether a matching prefix suffices and
  makes that decision invisible to the policy and its proofs.
- **Reuse existing slots.** Pack each 32-byte value into four words.
  Comparing them takes eight loads, four equalities, and three
  conjunctions. Two 16-byte ID slots per value are cheaper: four
  loads, two equalities, and a conjunction, or seven instructions.
  Both work for a fixed layout but say nothing about a 33rd byte.
  Neither establishes the actual extent of a borrowed input.
  Using ID slots also treats arbitrary chunks as identifiers.
- **Charge using actual lengths.** Preparation could compute a smaller
  cost from this invocation's views. That saves budget on short inputs
  but makes the required amount vary per call. Start with one reusable
  bound per validated program. Revisit this for whole-document operations.
- **Allow only exact arrays.** That would force the caller to classify
  every length mismatch in `matches` before invoking the policy. The
  bounded form lets the policy distinguish an ordinary mismatch from
  failure to meet the host contract.

## Prior art

- [Dependent ML][dml], section 2.4, contrasts reversing a list of
  length `n` with filtering it to some length `m <= n`. The two
  byte types express just this distinction for inputs.
- [Flux's `dot_k` example][flux] requires `k <= N`. A shared array
  size alone cannot justify a prefix read.
- [Low* buffers][low] connect a runtime length to a logical length.
  Keep both tied to the same immutable view.
- Rust distinguishes conversion to a [borrowed array][array] of
  exactly `N` bytes from [splitting off a chunk][chunk] when at least
  `N` bytes are present. Borrow the distinction without introducing
  a lifetime language into Shikaku.
- [EverParse 3D][everparse] can generate a whole-input wrapper with
  `--complete_wrappers` alongside the prefix validator. Recognition of
  a complete document is a separate obligation from matching a prefix.

## Design questions

- Should every declared byte slot be mandatory, even when unused?
  Yes. The contract must be independent of optimization.
  A load-only rule would match today's unused `id` slots but could
  remove a length obligation when a compiler folds `len`.
- Can a caller with a budget of 31 pairs run `matches` on an empty
  candidate? No. The static bound reserves 32 pairs on every call.
  How to expose the separate allowance in host APIs remains open.
- Should the first implementation impose a portable maximum below
  `u64::MAX` for declared lengths? A small target can borrow short
  inputs under a large bound, but cannot necessarily represent an
  exact array that large. This RFC keeps bounds mathematical and
  requires checked conversion of actual lengths, never truncation.

## Future possibilities

### Length evidence and selected views

A later primitive that accepts at most 64 bytes could also accept
an exact 32-byte value: `n = 32` implies `n <= 64`. More generally,
an exact or bounded length `K` implies a bound `N` when `K <= N`.
This would be a rule for primitive operands, not a change to the
identity of a generic record. Evidence must stay tied to the value
it describes. Checking one buffer cannot justify reading another.

Going the other way requires checking the actual length. For a target
of `K` bytes, distinguish two possible future operations:

| Operation | Succeeds when | Evidence on success |
| --- | --- | --- |
| Refine the entire value to `K` | `n = K` | Same bytes, exact length `K` |
| Split off a prefix of `K` | `K <= n` | First `K` bytes and the remaining `n - K` bytes, in order |

On failure **no refined view exists**. Returning an empty view would
confuse failure with a valid zero-length result. Returning a padded
view would invent bytes.

A second selection must fit the **first view**, not the original buffer.
For example, select four bytes at offset 2. Selecting a byte at offset
4 of that view must fail, even though byte 6 of the original exists.
A view must not expose neighboring bytes through its backing storage.

A subsequent binary pattern might bind two `uint<4>` values from a
single byte. Prove bounds relative to the current view, specify bit
order, and account for the remainder. A partial operation would need
a checked binding whose success path alone can use the result, or a
total primitive that combines the check and use. An eager match on
its own cannot do that.

Keep a failed comparison separate from a failed recognition step.
Negating equality legitimately accepts unequal values. Negating a
policy must never make a malformed credential recognizable. If a
protocol requires a valid document, establish [full recognition](../docs/MODES.md#start-from-the-verifier)
before passing fields to the policy, outside its negations and
alternatives. A valid prefix says nothing about an unconsumed suffix.
An encoded length is a claim to check against the bytes, never the
source of a view's extent. The format also determines which original
bytes are authenticated. Length proves neither origin nor authority.

### Bare slices and temporary storage

A bare `[u8]` at an entry could mean a **finite, already available**
input whose maximum is absent from the source. It would not denote an
infinite sequence, an input stream, or permission to allocate. The
embedding would still impose a limit. A shared deployment would have
to agree on that limit to get the same admission behavior.

For a whole-input operation with a trusted cost bound `a + b * n`,
one could substitute the actual admitted length `n` during preparation.
A length discovered only while parsing the document would come too
late. An embedding limit is not a portable bound for a Proofbuf schema.

Future operations producing bytes must account for the peak live
storage of outputs and temporary buffers. A view keeps its backing
storage live. Prove a bound before accepting caller-supplied scratch.
Borrowing the two inputs in `matches` requires no such scratch.

[arithmetic]: ../docs/ARITHMETIC.md#byte-lengths
[ranges]: https://doc.rust-lang.org/reference/expressions/range-expr.html
[array]: https://doc.rust-lang.org/core/primitive.array.html
[chunk]: https://doc.rust-lang.org/core/primitive.slice.html#method.split_first_chunk
[slice]: https://doc.rust-lang.org/reference/types/slice.html
[dml]: https://www.cs.cmu.edu/~fp/papers/pldi98dml.pdf
[flux]: https://flux-rs.github.io/flux/tutorial/06-consts.html
[low]: https://fstarlang.github.io/lowstar/html/LowStar.html
[everparse]: https://project-everest.github.io/everparse/3d.html
