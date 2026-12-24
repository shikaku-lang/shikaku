# Arithmetic without overflow

A service has accepted 90 bytes against a quota of 100. It should
accept 10 more, but not 11. The host supplies the number already used,
the requested count, and the limit, all in bytes. Here is the complete
[quota policy](../examples/quota.shk) in [Shikaku v0.1](GRAMMAR.md).

```rust
struct Quota {
    used: u64,
    request: u64,
    limit: u64,
}

predicate fits(q: Quota) {
    require q.used + q.request <= q.limit;
}

entry fits {
    q.used = word:0;
    q.request = word:1;
    q.limit = word:2;
}
```

After `lake build`, try both requests from `lean/`:

```sh
lake env lean --run Main.lean compile ../examples/quota.shk ../quota.shkc
cargo run --locked --manifest-path ../rust/Cargo.toml --example eval -- ../quota.shkc --words 90,10,100 --budget 9
cargo run --locked --manifest-path ../rust/Cargo.toml --example eval -- ../quota.shkc --words 90,11,100 --budget 9
```

The first prints `allow` and exits with status 0. The second prints
`deny` and exits with status 1. An evaluation error would exit with
status 2.

The question is whether the mathematical sum fits the quota. The
policy never asks for the sum as a machine word. Let `MAX = 2^64 - 1`.

| Used | Request | Limit | Answer | Why |
| ---: | ---: | ---: | :---: | --- |
| 90 | 10 | 100 | true | Equality is allowed. |
| 90 | 11 | 100 | false | The request exceeds the remaining 10 bytes. |
| 101 | 0 | 100 | false | The account is already over quota. |
| MAX | 0 | MAX | true | Nothing is left, and nothing is requested. |
| MAX | 1 | MAX | false | The mathematical sum is 2^64. |

Wrapping would allow the last request by comparing zero with `MAX`.
Saturating would allow it by comparing `MAX` with itself. Trapping would
lose the answer. The sum needs 65 bits, but the comparison needs only
one. It is false, and `!fits(q)` is true by ordinary Boolean negation.

## One new condition, no new opcode

The only new form is `a + b <= c`, a Boolean condition. Each operand
must resolve to a plain `u64` field. The compiler checks all three
before erasing [the source types](TYPES.md#source-types-and-representations). A
principal stored as a word does not thereby support addition. Nor are
two timestamps necessarily quantities one should add. The host still
has to supply plain words in the agreed units.

The [named grammar](GRAMMAR.md#named-policies) allows the condition in
requirements, alternatives, and match arms. This form excludes chained
sums, a bare sum, literals, and payload binders. To negate the comparison,
put it in a predicate and negate the call.

### Reuse the window proof

Write `u`, `r`, and `l` for `used`, `request`, and `limit`, interpreted
as natural numbers. The existing [window theorem](../lean/Shikaku/Time.lean)
`validAt_iff` says that `within(u, r, l)` tests whether the limit lies
in the half-open interval starting at `u` with width `r`:

```text
within(u, r, l)  iff  u <= l and l < u + r
```

If `u > l`, the sum cannot fit, even for a zero request. Otherwise the
window test says exactly that the limit is strictly below the sum.
Negating that test includes equality. Combining the two cases gives:

```text
u + r <= l  iff  u <= l and not within(u, r, l)
```

The first conjunct matters: `within(101, 0, 100)` is false. Negating
it alone would accept an account that is already over quota.

Here is the equivalent spelling with **existing** named constructs.
Substitute these predicates for `fits` above, keeping the record and
entry. A helper lets us negate a call in v0.1.

```rust
predicate crosses_limit(q: Quota) {
    require within(q.used, q.request, q.limit);
}

predicate fits(q: Quota) {
    require q.used <= q.limit;
    require !crosses_limit(q);
}
```

The [machine-word theorem](../lean/Shikaku/Time.lean) `validAt64_eq`
justifies the second step. Inside `within`, first check `u <= l`. Only
then subtract `u` from both sides of `l < u + r` to get `l - u < r`.
The difference fits in a word. The [Rust instruction](../rust/src/lib.rs)
uses `checked_sub` and returns false if the subtraction is impossible.
The preceding `require` is **not** what makes the subtraction safe.

The backends implement the same window in different ways. The
[generated Rust](../rust/tests/fixtures/quota.rs) widens both operands
to `u128` before adding. [Wasm](WASM.md#from-a-typed-expression-to-bytes)
can wrap the subtraction when the limit is below the start, but the
unsigned lower-bound check then forces the window to be false. Neither
backend exposes an intermediate sum to the policy.

### Check the cost

[`Expr.sumLe`](../lean/Shikaku/Core.lean) builds the same typed tree
as the explicit window spelling. For the three slots in `entry fits`,
the [bytecode table](GRAMMAR.md#bytecode)
gives this test vector. Bytes are hexadecimal. Depth starts at zero
and counts live operand values after each instruction.

| Work | Bytes | Depths |
| --- | --- | --- |
| Header | `53 48 4b 01` | |
| Load used and limit, compare | `02 00 02 02 0b 00` | 1, 2, 1 |
| Load used, request, and limit, test the window | `02 00 02 01 02 02 0c 00` | 2, 3, 4, 2 |
| Negate the window result, conjoin | `05 00 06 00` | 2, 1 |

The first answer stays live under the three window operands. The peak
is four values. There are nine instructions, so the program occupies
`4 + 2 * 9 = 22` bytes. The two repeated loads see the same snapshot.
Only three word slots are needed. No flag or ID inputs are required.

## When the program needs a number

A quota check and a balance update have different proof obligations.
Consider a future operation that returns `remaining = limit - used`.
If `used > limit`, there is no unsigned answer. Returning zero would
confuse an overdrawn account with one that spent exactly its limit.

Keep three interpretations separate:

| Context | Meaning of arithmetic |
| --- | --- |
| Specification | Use mathematical naturals for counts. State the precondition for subtraction explicitly: Lean's `Nat` subtraction stops at zero. |
| Sizes and proofs | Use finite natural constants and linear constraints over lengths and values. No machine overflow or target-dependent `usize` in the specification. |
| Execution | An ordinary word result must equal the mathematical result and be representable. A Boolean relation need only return the correct truth value. |

For future exact word operations on `u64` inputs, prove `a + b <= MAX`
before producing a sum and `b <= a` before producing `a - b`. Since
the inputs are nonnegative words, the other endpoint of each bound
follows immediately. A result can then be used as another operand.

**Prove safety where the operation executes.** This hypothetical
fragment must not license an unchecked subtraction:

```rust
// Proposed syntax. Reject a lowering that subtracts unconditionally.
require q.used <= q.limit;
require q.request <= q.limit - q.used;
```

The VM evaluates both requirements, both sides of an alternative, and
every [match arm](ENUMS.md), including loads in inactive arms. An
unused field needs no load. A failed requirement does not stop
execution. A compiler may instead prove the
**whole conjunction** equivalent to the total quota check above. It
cannot replace the second comparison in isolation using a fact that
holds only if the first succeeded.

For a genuinely conditional result, require a total operation with an
explicit failure case, or prove that every path to the emitted operation
checks its precondition first. A standalone bytecode validator cannot assume
a source refinement that has been erased. Until that boundary is
specified, defer instructions that produce arithmetic results.

### Keep the proof language small

Start with equality, order, addition, guarded subtraction, and scaling
by a known natural constant. For example, `8 * N` converts a byte count
to a bit count. An unknown count times an unknown width falls outside
this fragment. Defer general multiplication, division, shifts, signed
words, and modular or saturating operators. None is implicit in `+`.

First prove a fixed collection of rewrites in Lean. The existing
[grant proof](../lean/Shikaku/Time.lean) uses [`omega`][omega] for
linear arithmetic. Proving each rewrite once for all inputs avoids
running a solver when a policy is loaded. If we later infer refinements,
bound the compiler's work and reject obligations it cannot discharge.
A timeout is not evidence that a policy must deny, or that it is safe.

## Byte lengths

Suppose a credential has a fixed 32-byte tag and a variable payload.
This **proposed** declaration uses a natural number parameter for a
length known when the entry is specialized:

```rust
struct Credential<const N: nat> {
    tag: [u8; 32],
    payload: [u8; 0..=N],
}
```

For `Credential<4096>`, the payload can be empty or contain all 4,096
bytes. The range describes possible **lengths**, not byte values or
valid indices. The syntax borrows Rust's [array notation][array] and
[range endpoints][range]. The bounded form is specific to this proposal.

| Type | Constraint on actual length `n` |
| --- | --- |
| `[u8; N]` | `n = N` |
| `[u8; 0..=N]` | `0 <= n <= N` |
| `[u8; 0..N]` (reserved) | `0 <= n < N`, excluding `N` |

Start with the first two forms and only `u8` elements. At `N = 0`
both admit exactly the empty string. The exclusive range `0..0`
would admit no length. Keep the inclusive endpoint directly rather
than computing `N + 1` in a machine word. Check concrete sizes against
format and host limits before allocating or converting them.

For a 12-byte payload with a 4,096-byte bound, a slice starting at
offset 10 can take two bytes, not three. Reuse the quota relation with
`used = offset`, `request = count`, and `limit = n`:

```text
offset + count <= n
```

A zero-byte slice at offset 12 fits. A byte read there does not.
Checking against 4,096 would authorize reading beyond the supplied
data. The host or a checked decoder must establish the actual length
from the bytes, not trust a length field inside them. For a malformed
credential within the input bound, recognition failure is an ordinary
outcome that the verifier must handle before using any fields.

The [generic declaration](GENERICS.md#other-use-cases) fixes a maximum
at specialization. A refinement connects a runtime value to it, here
`n <= N`. Neither tells us how many copies are live. Leave the array
ABI, slicing API, wire format, and crypto extensions to separate proposals.

## Admission before execution

**Every admitted authorization program must terminate with a well-defined
result, within a statically established resource bound.**

This is a design goal. Admission here is the decision to *run* a
program with a particular input snapshot and resources. It does not
authorize the requested action. In the [ShellGuard example](../examples/status.shk),
the host must be able to run the policy both when it accepts the
request and again before sending the reply.

1. **Validate the bytes once.** The [Rust VM](../rust/src/lib.rs)
   already checks the stack shape and the limits of 32 live values and
   1,024 instructions. It derives the peak depth, required table lengths,
   and exact instruction count without reading facts. Keep deriving
   these from arbitrary bytecode. No header change is needed. A future
   hint is worth adding only if checking it independently costs less
   than deriving the bound. A smaller claim must never lower the cost
   the VM charges.
2. **Prepare each invocation.** Before executing any instruction,
   `Program::evaluate` checks the instruction budget, then compares the
   lengths of the flag, word, and ID tables with the validated minima.
   With two words and a budget of eight the quota example returns
   `BudgetExceeded`. Raising the budget to nine gives `MissingInput`.
   Even if the first comparison is false, the VM needs all three words.
3. **Return a decision.** With the third word supplied and a budget
   of nine, the quota returns a Boolean. A false predicate is a
   completed decision.
   A failed admission produces no decision. Neither permits the requested
   action. The host still owns state changes, including suppression of a
   [committed handoff](../README.md#where-were-headed) on a failed final check.

The Lean theorem [`preparation_iff`](../lean/Shikaku/Preparation.lean)
extends [`validation_iff`](../lean/Shikaku/Validation.lean) to finite
facts. For any decoded program the three checks above are necessary
and sufficient for a Boolean result in the model. This does not prove
the Rust implementation or a byte workspace bound. Nor does a count of VM
instructions measure cycles or guarantee a deadline. Validation itself
must remain bounded on malformed input, outside the execution budget.

### Three different memory bounds

Consider a future operation that borrows a payload, retains a 32-byte
tag, and computes a second 32-byte tag. If both tags occupy workspace
while the primitive needs another `S` bytes of scratch, this step needs
`32 + 32 + S` bytes there, assuming no padding or other live allocations.
Releasing one tag after the call does not reduce that peak.

| Resource | What must be bounded |
| --- | --- |
| Operand stack | Live values or descriptors, including earlier results under the current operands. |
| Byte workspace | Simultaneously live owned bytes, outputs, padding, and temporary storage *during* each operation. A view keeps its backing storage live. |
| Native stack | Frames and spills of the compiled interpreter and native routines on the target. Check this separately for the actual build. |

Keep the Rust VM `no_std` and allocation-free. Borrow immutable input
bytes and, if necessary, let the caller supply a fixed region of scratch
memory. Check size calculations themselves for overflow. Never silently
truncate a length or fall back to the heap.

A future operation whose cost varies with length must have a safe
upper bound that the VM can compute **before** running it. Use declared
maxima, or validated input lengths when available at preparation.
A length discovered only by running a decoder cannot be a prerequisite
for budgeting that decoder. Count all eagerly evaluated arms. Reject
unknown costs, missing primitive contracts, and unrepresentable bounds.
This adds no new metering scheme to v0.1.

The proof target is a bound at **every step**, including work internal
to an instruction, for every input the preparation checks accept. It
must hold for arbitrary admitted bytes, even with no compiler involved.
An upper bound need not be tight. Native implementations must separately
meet their contracts for results, termination, and resource use.

## What the checks establish

1. [`Quota.lower_eq`](../lean/Shikaku/Quota.lean) proves equality with
   the mathematical comparison for any three word slots, even aliases.
   `Quota.finite_decision` connects the 22 literal bytes to that answer
   for every triple of `UInt64` inputs. See the [proof audit](AUDIT.md).
2. [Compiler tests](../lean/Check.lean) compare both source spellings
   with those bytes. They check type errors, expansion limits, negation,
   alternatives, and eager evaluation of inactive match arms. This
   connection from text to the typed tree is tested, not proved.
3. The [Rust VM and generated Rust](../rust/tests/quota.rs) and
   [generated Wasm](../tests/wasm/src/main.rs) must agree with an
   independent `u128` sum on 2,744 triples. The [Kani harness](AUDIT.md#check-the-generated-rust)
   checks both Rust paths for every triple on this fixed program.

**Future work.** Start with concrete byte lengths and restricted constant
parameters. Prove the slice relation using actual lengths. Require a
workspace proof and an independently checkable cost rule before admitting
byte operations. Defer reusable word results until their safety conditions
survive lowering.

## Prior art

- [Dependent ML][dml], section 2.4, distinguishes preserving a sequence's
  exact length from bounding the length of a filtered result. [Flux][flux]
  shows why matching array sizes still leave a runtime prefix to check.
- [Low*][lowstar] and the [F* integer interfaces][fstar] distinguish
  modular addition from addition with a proof that the result fits.
  Shikaku starts smaller by proving just the comparison.
- [Cryptol's HMAC example][hmac] expresses the hash input length as a sum
  of byte counts. [SAWCore][saw] models finite sequences as vectors.
  These are logical shapes, independent of physical storage.
- [Simplicity][simplicity], Figure 3 and Theorem 3.2, bounds peak live
  cells on the Bit Machine. [EIP-5450][eip] illustrates checking a declared
  stack bound against the code. Shikaku can currently derive its own.
- [End-to-End Verification of Stack-Space Bounds for C Programs][stack]
  addresses the separate problem of preserving a bound through native
  compilation.

[array]: https://doc.rust-lang.org/reference/types/array.html
[range]: https://doc.rust-lang.org/reference/expressions/range-expr.html
[omega]: https://lean-lang.org/doc/api/Lean/Elab/Tactic/Omega.html
[dml]: https://www.cs.cmu.edu/~fp/papers/pldi98dml.pdf
[flux]: https://flux-rs.github.io/flux/tutorial/06-consts.html
[lowstar]: https://arxiv.org/abs/1703.00053
[fstar]: https://fstar-lang.org/tutorial/book/part3/part3_interfaces.html#bounds-checked-addition-and-subtraction
[hmac]: https://www.galois.com/articles/specifying-hmac-in-cryptol
[saw]: https://github.com/GaloisInc/saw-script/blob/master/cryptol-saw-core/saw/Cryptol.sawcore#L343-L353
[simplicity]: https://blockstream.com/simplicity.pdf#page=15
[eip]: https://eips.ethereum.org/EIPS/eip-5450
[stack]: https://cs.yale.edu/homes/hoffmann/papers/veristack2013TR.pdf
