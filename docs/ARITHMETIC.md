# Arithmetic without overflow

Shikaku can compare a sum with a limit even when the sum is too large
to store in a machine word. The policy asks a yes/no question about
the exact mathematical sum.

## What has to fit in a word?

Each unsigned 64-bit input fits in one word. Call the largest possible
input `MAX = 2^64 - 1`. Adding one to `MAX` takes 65 bits. If we stored
the result in a wrapping word, the next comparison would see zero.

For a quota check, we only need to know whether the request fits in
the space left. Once we know that usage is at or below the limit,
we can subtract it from the limit. The remaining space fits in one
word even when the proposed total would overflow.

## Check a write against a quota

A service has accepted 90 bytes against a quota of 100. It should
accept 10 more, but not 11. The host supplies the number already used,
the requested count, and the limit, all in bytes. Here is the
[quota policy](../examples/quota.shk) in [Shikaku v0.2](GRAMMAR.md).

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
cargo run --locked --manifest-path ../rust/Cargo.toml --example eval -- ../quota.shkc --words 90,10,100 --budget 4
cargo run --locked --manifest-path ../rust/Cargo.toml --example eval -- ../quota.shkc --words 90,11,100 --budget 4
```

The first prints `allow` and exits with status 0. The second prints
`deny` and exits with status 1. An evaluation error would exit with
status 2.

What if the account is already full? Try the same comparison at
the ends of the word range.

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

## Compare a proposed state change

A host can supply the balance before and after a transfer. The policy
checks the relation between those values. The host still has to commit
the checked transition against the same snapshot.

```rust
struct Transfer {
    before: u64,
    amount: u64,
    after: u64,
}

predicate debit(t: Transfer) {
    require t.after + t.amount == t.before;
}

entry debit {
    t.before = word:0;
    t.amount = word:1;
    t.after = word:2;
}
```

The equation implies `amount <= before` because `after` is nonnegative.
For a balance of 10 and a debit of 11 there is no acceptable new balance.
Even the wrapped answer `MAX` fails: `MAX + 11` is greater than 10.
To check a credit, write `t.before + t.amount == t.after`. Neither
predicate determines who may move the money.

The [grammar](GRAMMAR.md#named-policies) allows exactly one sum, on either
side of `==`, `!=`, `<`, or `<=`. Each input is a plain unsigned field,
a plain unsigned payload in scope, or a decimal literal from 0 through
18446744073709551615. The compiler rejects larger literals. A literal
above 255 costs eight extra bytes but still takes one instruction.
A nominal word could stand for a time or an object ID. It does not
acquire arithmetic just because the VM stores it in a word.

### Three comparisons suffice

Let `a` and `b` be the addends and `c` the other operand. The VM tests
`a + b == c`, `a + b < c`, or `a + b <= c`. The compiler swaps equality
operands freely and negates equality for `!=`. By total order,
`c < a + b` negates `a + b <= c`, and `c <= a + b` negates `a + b < c`.
No endpoint needs incrementing. In particular, when the sum exceeds
`MAX`, all three direct tests are false and all three complements true.

The [Rust VM](../rust/src/lib.rs) first tries to subtract `a` from `c`.
If `a > c`, even adding zero exceeds `c`. Otherwise the remaining
capacity is representable, and subtracting the same `a` on both sides
preserves each comparison:

```text
a + b <= c   iff   a <= c and b <= c - a
a + b <  c   iff   a <= c and b <  c - a
a + b == c   iff   a <= c and b == c - a
```

[Generated Rust](../lean/Shikaku/Rust.lean) instead widens both addends
to `u128` before adding. [Wasm](WASM.md) computes the difference eagerly,
but its first test masks any wrapped difference. Lean proves this
arithmetic identity for all three selectors in `Wasm.sumCmp_eq`.

### Check the cost

The [quota](../examples/quota.shk) emits the following bytes in hex:

| Bytes | Action | Live values afterward |
| --- | --- | ---: |
| `53 48 4b 01` | Read the fixed header | 0 |
| `02 00` | Load used | 1 |
| `02 01` | Load request | 2 |
| `02 02` | Load limit | 3 |
| `0d 02` | Test the inclusive bound | 1 |

That is four instructions, three live values at peak, and 12 bytes
including the header. A complement adds one instruction and two bytes,
with the same peak. The same rule can be expressed with a window test.
First require `used <= limit`. That rules out a limit below the window.
Excluding the window then means `used + request <= limit`.

The window expansion costs nine instructions, four live values at peak,
and 22 bytes. [`Quota.window_eq_sum`](../lean/Shikaku/Quota.lean) proves
that the two encodings return the same decision at their respective
budgets. Update readers before shipping new bytecode: v0.1 rejects
opcodes 13 through 15.

## Narrow inputs

A device can report two four-bit counters and a five-bit limit.
The [narrow quota](../examples/narrow.shk) changes just the field
types of the [original quota](../examples/quota.shk):

```rust
struct Quota {
    used: uint<4>,
    request: uint<4>,
    limit: uint<5>,
}

predicate fits(q: Quota) {
    require q.used + q.request <= q.limit;
}
```

Each counter holds 0 through `2^4 - 1 = 15` bytes. The sum may
reach 30, and `q.limit` can hold up to `2^5 - 1 = 31`. The comparison
still uses the mathematical sum. There is no four-bit intermediate.
Try these commands from `lean/`:

```sh
lake env lean --run Main.lean compile ../examples/narrow.shk ../narrow.shkc
cargo run --locked --manifest-path ../rust/Cargo.toml --example eval -- ../narrow.shkc --words 15,1,16 --budget 16
cargo run --locked --manifest-path ../rust/Cargo.toml --example eval -- ../narrow.shkc --words 16,0,16 --budget 16
```

Both sums equal the limit. Only the first request passes. In the
second, the host has put 16 into `word:0`, outside the declared range.
With complete tables and enough budget, this gives `false`. An absent
slot gives `MissingInput` instead. A host that needs to distinguish
malformed data from policy denial must check the format before calling
the VM.

The first four instructions are exactly the [quota body](#check-the-cost).
Then, for each narrow slot in ascending order, keep the accumulated
answer on the stack and check the full host word against its maximum.
Here is the first check in hex:

| Bytes | Action | Live values afterward |
| --- | --- | ---: |
| `02 00` | Load `used` from `word:0` | 2 |
| `04 0f` | Push 15 | 3 |
| `0b 00` | Test `used <= 15` | 2 |
| `06 00` | Conjoin with the previous answer | 1 |

Repeat for `request <= 15` and `limit <= 31`. Each check ends
with one answer, so the peak stays at three values. In total the
program costs `4 + 3 * 4 = 16` instructions and occupies
`4 + 2 * 16 = 36` bytes including the header. At nine bits the
maximum first exceeds 255, so a check uses eight more bytes for
the [wide literal](GRAMMAR.md#bytecode). At 64 bits every host
word fits and there is no check.

These checks belong to the entry, outside every call, alternative,
and negation. A helper that returns false on bad input could otherwise
turn a bad input into permission when the policy negates the call.
The checks constrain the final answer. Because the VM evaluates the
body too, they cannot make a partial operation safe.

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
every [match arm](ENUMS.md), including loads in inactive arms. Even
an unused narrow field gets a range check. A failed requirement does
not stop execution. A compiler may instead prove the
**whole conjunction** equivalent to the total quota check above. It
cannot replace the second comparison in isolation using a fact that
holds only if the first succeeded.

For a genuinely conditional result, require a total operation with an
explicit failure case, or prove that every path to the emitted operation
checks its precondition first. A standalone bytecode validator cannot assume
a source refinement that has been erased. Until that boundary is
specified, defer word results. The v0.2 instruction set is still under
review. A proposal for a word result should explain why a relation
over the inputs and a proposed result cannot express the policy.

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

The [upload window](../examples/upload-window.shk) uses a
[constant parameter](GENERICS.md#constant-parameters) for the largest
payload it will accept. Its predicate compares the requested endpoint
with the **actual** length of the borrowed view.

```rust
struct Upload<const N: nat> {
    payload: [u8; 0..=N],
    offset: u64,
    count: u64,
}

predicate fits(upl: Upload<4096>) {
    require upl.offset + upl.count <= len(upl.payload);
}
```

For `Upload<4096>`, the payload can be empty or contain all 4,096
bytes. [RFC 0002](../rfcs/0002-byte-inputs.md) borrows Rust's
[array notation][array] and [range endpoints][range]. The bounded
form describes a range of lengths and is specific to Shikaku.

| Type | Constraint on actual length `n` |
| --- | --- |
| `[u8; N]` | `n = N` |
| `[u8; 0..=N]` | `0 <= n <= N` |
| `[u8; 0..N]` (reserved) | `0 <= n < N`, excluding `N` |

The compiler accepts the first two forms with `u8` elements. At `N = 0`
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

In the [Lean model](../lean/Shikaku/Bytes.lean), `Bytes.fits_iff`
proves this rule for any admitted view and any two `u64` operands.
A zero-byte slice at offset 12 fits. A byte read there does not.
Checking against 4,096 would authorize reading beyond the supplied
data. The host or a checked decoder must establish the actual length
from the bytes, not trust a length field inside them. For a malformed
credential within the input bound, recognition failure is an ordinary
outcome that the verifier must handle before using any fields.

The [bytecode](GRAMMAR.md#byte-contracts) loads both words and one
view, replaces the view with its length, and compares the sum.
That takes five instructions and three live operands at peak.
The VM examines no byte pairs to obtain the length.

For [fingerprint equality](../examples/fingerprint.shk) the VM reserves
work in **byte pairs**. Unequal lengths require no content comparison.
Equal lengths fit both declared maxima, so at most `min(32, 64) = 32`
pairs can be compared. Reserve all 32 even for an empty candidate.
Two such comparisons reserve 64 pairs, even in different match arms.
The validator rejects a total above `u64::MAX` before execution.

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
   and exact instruction count without reading facts. For marker `02`
   it also checks the contract table and derives the pair budget from
   every byte comparison.
2. **Prepare each invocation.** Before executing any instruction,
   `Program::evaluate` checks the instruction budget, then compares the
   lengths of the flag, word, and ID tables with the validated minima.
   With two words and a budget of three the quota example returns
   `BudgetExceeded`. Raising the budget to four gives `MissingInput`.
   All three loads are unconditional. For marker `02`,
   [`bytes::Program::evaluate`](../rust/src/bytes.rs) checks both
   budgets first, instructions before pairs. Then it checks coverage
   of all four tables before checking individual view lengths, even
   for unused slots.
3. **Return a decision.** With the third word supplied and a budget
   of four, the quota returns a Boolean. A false predicate is a
   completed decision.
   A failed admission produces no decision. Neither permits the requested
   action. The host still owns state changes, including suppression of a
   [committed handoff](../README.md#where-were-headed) on a failed final check.

The Lean theorem [`preparation_iff`](../lean/Shikaku/Preparation.lean)
extends [`validation_iff`](../lean/Shikaku/Validation.lean) to finite
facts for scalar programs. For marker `02`, [`Validated.admission_iff`](../lean/Shikaku/ByteVM.lean)
characterizes when the Lean evaluator returns a decision. The [view
proofs](../lean/Shikaku/Bytes.lean) establish the per-comparison bound
and [`totalCharge_eq`](../lean/Shikaku/ByteCost.lean) accounts for a
given list of charges. Equivalence with the Rust VM remains open.
Neither budget measures native cycles.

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

The proof target is a bound at **every step**, including work internal
to an instruction, for every input the preparation checks accept. It
must hold for arbitrary admitted bytes, even with no compiler involved.
An upper bound need not be tight. Native implementations must separately
meet their contracts for results, termination, and resource use.

## What the checks establish

1. [`Quota.lower_eq`](../lean/Shikaku/Quota.lean) proves equality with
   the mathematical comparison for the window expansion, even with
   aliased inputs. `Quota.finite_decision` connects the 12 literal bytes to that answer
   for every triple of `UInt64` inputs. See the [proof audit](AUDIT.md).
2. [Compiler tests](../lean/Check.lean) check all eight spellings
   against literal byte vectors. They check type errors, expansion limits, negation,
   alternatives, and eager evaluation of inactive match arms. This
   connection from text to the typed tree is tested, not proved.
3. The [Rust VM and generated Rust](../rust/tests/quota.rs) and
   [generated Wasm](../tests/wasm/src/main.rs) must agree with an
   independent `u128` sum on 2,744 triples. The [Kani harness](AUDIT.md#check-the-generated-rust)
   checks all three fixed VM comparisons and the generated Rust quota
   function for every triple.
4. For the [narrow quota](#narrow-inputs), the [Rust tests](../rust/tests/narrow.rs)
   and [Wasm driver](WASM.md#check-the-binaries) cover all
   `16 * 16 * 32 = 8,192` valid triples. Add the first invalid value
   and `u64::MAX` for each field and there are `18 * 18 * 34 = 11,016`
   cases. The [oracle](../rust/tests/fixtures/narrow_cases.rs) checks
   the ranges and the sum independently of the compiler.
5. [Byte input tests](../rust/tests/byte_inputs.rs) check the two
   programs against independent byte literals, borrowed subviews,
   and a widened sum, including admission and budget errors.

For any successfully compiled byte plan, [`lower_correct`](../lean/Shikaku/ByteLower.lean)
recovers the scalar instructions for the actual lengths. The
[driver proofs](../lean/Shikaku/ByteCorrect.lean) also cover the errors
that stop a call before it reaches the sum.

**Future work.** Require a workspace bound and a checkable cost rule
for operations that produce new bytes. Defer reusable word results
until their safety conditions survive lowering.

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
