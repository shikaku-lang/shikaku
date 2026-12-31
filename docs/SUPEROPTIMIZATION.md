# Superoptimization and information loss

A superoptimizer searches for the cheapest program that does a specified
job. A compiler might already have a perfectly good implementation. To
improve on it we need to know what the caller can observe, which
instructions we may use, and what each one costs.

Consider a program that chooses between two values. We can save a
register by overwriting one of them partway through. Overwrite the wrong
one and no amount of cleverness in the remaining instructions can
recover the answer. **Can we recognize that mistake before we finish
writing the program?**

This guide follows that question from a [selector used by
`superoptimize`](../rust/superoptimize-derive/src/window.rs) to a
[separate Rust experiment](../tests/solvers/sat-window/src/bin/structure.rs).
The [current 512-byte table](#what-the-current-table-proves) comes
with a Lean proof. The experiment changes the instruction set.
You can [run it separately](#reproduce-the-experiment).

| Question | How earlier work helps |
| --- | --- |
| [When can we discard a partial program?](#same-state-after-two-inputs) | Gadouleau and Riis describe the information each step must preserve. |
| [How short is the shortest program?](#where-have-we-seen-this-byte-before) | Windows graphics and Saarinen's RISC-V table give us concrete programs to compare. |
| [What if the caller already did some work?](#which-rows-can-the-caller-supply) | An incompletely specified Boolean function lets us reuse the same table to find a shortest suffix. |
| [Can we fit twice as many answers?](#can-we-pair-a-function-with-its-complement) | Norton's complement trick suggests trying other pairings, including [even parity](#why-even-parity-works). |
| [Why can changing one answer cost so much?](#why-changing-one-row-can-be-expensive) | Schnorr and Stockmeyer give two routes to a lower bound. |
| [Can we recover an answer we still need?](#can-a-proof-give-us-the-rest-of-the-program) | Lee and colleagues show how a SAT proof can supply a function. Our [four-input selector](#a-fourth-input-changes-what-we-can-compute) shows why we might be unable to run it. |
| [What can the caller observe?](#what-can-the-caller-observe) | Hunt, Sands, and Stucki connect the same information ordering to confidentiality. |

## When may we overwrite an input?

Signed addition can overflow. A saturating add returns the mathematical
sum if it fits and the appropriate limit otherwise. Assume we have
computed the wrapped sum, the limit, and a mask containing a copy of the
overflow bit in every position. All that remains is to choose.

The same rule works on each bit. Call the original bits `x` and `y`,
and the control bit `z`. We want `x` when `z` is clear and `y` when
it is set. In Rust we can state the rule without committing to a way
to implement it.

```rust
fn select(x: bool, y: bool, z: bool) -> bool {
    if z { y } else { x }
}

assert!(!select(false, true, false));
assert!(select(false, true, true));
```

Give ourselves two writable registers X and Y. They start with `x`
and `y`. The register Z holds `z` throughout. Each instruction combines
a writable register with any register using AND, OR, or XOR, and writes
the answer back to the first register. Both reads see the old state.
Each instruction costs one update. Return X. We can discard the final Y.
There are no implicit temporaries, loads, flags, or branches.

Try starting with `X &= Z`. When Z is clear this throws away precisely
the bit we promised to return.

| Original `(x, y, z)` | After `X &= Z`, live `(X, Y, Z)` | Required X at the end |
| --- | --- | ---: |
| `(0, 0, 0)` | `(0, 0, 0)` | 0 |
| `(1, 0, 0)` | `(0, 0, 0)` | 1 |

Every remaining instruction sees the same operands in both runs.
It produces the same next state. Repeat that argument for as many
instructions as we like. These two rows rule out **every program
starting with this update**.

Here is a better use of the two registers. Record where the values
differ, keep only the differences we need, and flip those bits in X.

```rust
fn select_bits(mut x: u32, mut y: u32, z: u32) -> u32 {
    y ^= x;
    y &= z;
    x ^= y;
    x
}

assert_eq!(select_bits(0b1010, 0b1100, 0b0101), 0b1110);
```

After the first update we can recover the old Y by XORing with X
again. After the second we cannot. For `z = 0`, both choices of the
old Y now give the same state, and both require the same answer, X.
For `z = 1`, the last update computes `x ^ (y ^ x)`, which is `y`.

The program succeeds because it loses information **exactly where
the answer ceases to depend on it**. The argument works even if the
control bits differ across a word.

## Two ways to stop searching

A *prefix* is the part of the program we have already chosen. A
*suffix* is any legal way to finish it. Look at a table whose rows
are all possible inputs and whose columns are the registers after
the prefix. We can compare either two programs or two rows.

### Same state after two programs

Suppose two prefixes leave exactly the same register values on every
row. We can append the same suffix to either one. With unit costs, we
can keep just the shorter prefix. In a tie we can keep the one we
found first.

We must compare every value a suffix can read. The empty prefix and
`Y ^= Y` agree on X. Append `X ^= Y` and the first computes `x ^ y`
while the second returns `x`. Only at the end can we compare X alone.

This explains why the [table generator](../tests/solvers/sat-window/src/bin/boolean.rs)
remembers **pairs** of columns during the search and records **one**
column in the answer. The read-only columns are the same for every
program. Breadth-first search tries shorter prefixes first, so the
first visit to a pair is enough. If costs vary, we need a cheapest
path to the pair under the chosen cost model. If a prefix can already
have leaked a secret, register values alone cannot tell us whether
to keep it.

### Same state after two inputs

Now fix one prefix. Group input rows that have the same live state.
These groups form a *partition*. Each row belongs to exactly one group.
Further deterministic updates can combine groups. They can never split
a group, provided we included everything the remaining program can read.

Let `state(a)` be that complete state on row `a`, and let `want(a)`
be the requested answer. For every pair of rows we need

```text
state(a) == state(b)  implies  want(a) == want(b)
```

This is called **refinement**. Every group made by `state` must fit
inside one group made by `want`. One pair that violates the implication
is a small, independently checkable reason to prune the prefix.

Gadouleau and Riis call this **dominance** in
[*Memoryless computation*, Definition 3](https://arxiv.org/pdf/1111.6026#page=4).
In their terms the state after each step dominates the state after
the next. Follow that chain to the end and read just X. The answer
must be a function of the state at every earlier step. Here
*memoryless* means that the program computes in place, with no
extra storage. The registers themselves remember quite a lot.

Keep the read-only inputs in `state`. Two runs that agree on X and Y
but disagree on Z can still be distinguished by `X ^= Z`. Conversely,
if the program can reload the original X from memory, the two rows
in our failed selector example have yet to become indistinguishable.

Passing this test means we could label each remaining group with the
right answer. We still have to build a suffix that computes those
labels using our instructions. Even two prefixes that induce the same
partition can have different costs to finish. With a NOT instruction,
X and its complement distinguish exactly the same rows. Only one can
return the original X for free.

## A search we can do once

For three input bits there are eight rows. Number them by
`x + 2*y + 4*z`, so the low bit of the row number is `x`. Store the
answer for row zero in the low bit of a byte. A byte now names one
of the 256 possible functions. The byte for X alternates zero and
one. Y changes every two rows and Z every four.

```rust
let (mut x, mut y, z) = (0xaa_u8, 0xcc_u8, 0xf0_u8);
y ^= x;
assert_eq!(y, 0x66);
y &= z;
assert_eq!(y, 0x60);
x ^= y;
assert_eq!(x, 0xca);
```

We just ran the program on every input at once. The low four bits of
`0xca` copy X and the high four copy Y. A different program giving the
same byte computes the same function of the three inputs.

What if we want the overflow test itself? Bind `x`, `y`, and `z` to
the signs of the left operand, right operand, and wrapped result.
Addition overflows when the operands have the same sign and the result
has the other sign. Only rows 3 and 4 qualify. For subtraction the
operands must differ in sign and the result must differ from the left
operand. That selects rows 1 and 6.

| Question | Set bits | Mask | Minimum updates |
| --- | --- | --- | ---: |
| Did addition overflow? | 3, 4 | `0x18` | 3 |
| Did subtraction overflow? | 1, 6 | `0x42` | 3 |
| Which bit should we return? | 1, 3, 6, 7 | `0xca` | 3 |

The operation determines the mask at compile time. The operands
determine a row at run time. The macro looks up a **program** by its
public mask and emits arithmetic. The generated code never uses a
secret input to index this table.

### What the current table proves

With AND, OR, and XOR, three zeros stay zero. That rules out every
mask with bit zero set. The [current table](../rust/superoptimize-core/src/boolean/table.rs)
supplies a program for each of the other 128 masks. One `u32` per
program costs 512 bytes. The [encoding](../tests/solvers/sat-window/#can-one-search-answer-every-three-input-query)
stores a length and up to five updates.

Why trust the first path the generator found? We can check the result
without trusting its search order. [Lean](../lean/superoptimize/Boolean.lean)
decodes the words and compares each output with the requested byte.
A [separate lower bound](../lean/superoptimize/BooleanLower.lean)
covers all programs through four updates, including prefixes the
generator skipped. There are 18 choices per step, so that amounts to
`1 + 18 + 18^2 + 18^3 + 18^4 = 111,151` programs. No longer program
can beat a witness of length at most five.

Try replacing the empty program for `0xaa` with `X &= X`. Every answer
still agrees. The cost check fails. In
[`Superoptimize.Boolean.optimal`](../lean/superoptimize/Boolean.lean)
a successful lookup requires both correctness and minimum length.
Failure rules out any program in that instruction set.

The [SAT experiment](SAT.md) asks a related question with different
competitors. It can rule out an overflow circuit with only two binary
gates even if it may choose any two-input truth tables. The register
proof covers every mask in its smaller instruction set. The
[recipe certificate](../rust/superoptimize-core/src/search.rs) then
compares eligible implementations for one target. These are three
different meanings of *shortest*.

### Which rows can the caller supply?

The [opening example](#when-may-we-overwrite-an-input) ruled out
`X &= Z`. Try clearing the opposite bits. Suppose the caller has
already computed `word & !mask`. Start the suffix with that value in
X, the mask in Y, and the endpoint in Z. The requested result on
the original rows is still `0xca`. Which truth table should we ask
for in the **new** register order?

If Y is clear we want X. If Y is set we want Z. That sets rows
1, 5, 6, and 7, giving `0xe2`. But consider row 3. The suffix would
see X and Y both set. Where could that X have come from? The caller
cleared it wherever Y was set. Row 7 is impossible for the same
reason. On those two rows either answer works.

This is an *incompletely specified Boolean function*. A *care mask*
marks the rows on which the answer matters. Here it is
`0xff ^ (1 << 3) ^ (1 << 7) = 0x77`. The other rows are called
*don't-cares*. A *completion* chooses an answer for each of them.
For two free bits we have four choices.

| Completion | Answer on row 3 | Answer on row 7 | Minimum updates |
| --- | ---: | ---: | ---: |
| `0x62` | 0 | 0 | 3 |
| `0x6a` | 1 | 0 | 2 |
| `0xe2` | 0 | 1 | 4 |
| `0xea` | 1 | 1 | 2 |

Both shortest programs start with `Y &= Z`. The first finishes with
`X ^= Y`, the second with `X |= Y`. They agree because the retained
bits and the replacement bits cannot overlap. The [Rust search](../rust/superoptimize-core/src/boolean.rs)
keeps the lower table on ties. Drop the prefix and set the word and
mask bits to one and the endpoint bit to zero. XOR now returns one
where selection promised zero. The prefix is part of the contract.

`synthesize_from` derives this contract. For each original row it reads
the three live bits and marks the corresponding state as needing a one
or a zero. For this blend those two sets are `0x62` and `0x15`. If
they overlap, we have found a [pair of indistinguishable inputs](#same-state-after-two-inputs)
with different required answers. Otherwise their union is the care
mask. The macro supplies just the original goal and the live columns.

```rust
use superoptimize::boolean::{INPUTS, synthesize_from, synthesize_with_care};

let [word, limit, mask] = INPUTS;
let select = (word & !mask) | (limit & mask);
let live = [word & !mask, mask, limit];
let suffix = synthesize_from(select, live).unwrap();
assert_eq!(Some(suffix), synthesize_with_care(0xe2, 0x77));
assert!(suffix.computes(select, live));
assert!(!suffix.computes(select, [word, mask, limit]));
```

Every suffix computes *some* complete truth table. A cheaper suffix
would therefore give a cheaper program for one of the matching
completions. The [completion proof](../lean/superoptimize/BooleanCare.lean)
rules this out. The [prefix proof](../lean/superoptimize/BooleanPrefix.lean)
shows why satisfying the derived demands is equivalent to satisfying
the original request. The two-update bound excludes the prefix. The
ordinary three-update selector starts with different registers.

### When is preserving information enough?

Try synthesizing the signed addition overflow test, `0x18`. If our
first update is `X &= Z`, rows 2 and 3 both become `(0, 1, 0)`. Only
row 3 should signal overflow. We can abandon this prefix and every
extension of it. We only needed two rows to demonstrate the mistake.

What if we try every pair and find no conflict? For a general machine,
this tells us that *some function* of the live registers gives the
answer. We may lack the instructions to compute it. For example,
the original registers distinguish all eight rows, but even then we
cannot compute the function `0x01`. It requires one on three zeros.

For this machine we can say exactly when the converse holds.

1. Start with a target that returns zero on three zeros. Every prefix
   of AND, OR, and XOR updates leaves those zeros intact.
2. Give each reachable register triple its required answer. The pair
   test guarantees that every input reaching that triple agrees. In
   particular, any input that reaches three zeros must want zero.
3. Fill the unreachable rows with zero. The resulting complete truth
   table has bit zero clear. We already have a program of at most
   five updates for every such table.

So **five remaining updates suffice for every prefix that passes the
test**. [`prefix_complete`](../lean/superoptimize/BooleanPrefix.lean)
proves this for prefixes of arbitrary length. For registers supplied
by the caller, `finish_iff` retains the separate check on the all-zero
state. The caller could have used operations outside our grammar.

How much does this prune? The [Rust test](../rust/superoptimize/tests/prefixes.rs)
counts every program of each exact length, including redundant updates.
A state here is the pair of complete truth tables in X and Y. Z stays
fixed. A viable state admits some suffix, with no tighter budget imposed.

| Updates | Programs | Viable programs | Distinct states | Viable states |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 18 | 8 | 15 | 5 |
| 2 | 324 | 68 | 127 | 18 |
| 3 | 5,832 | 600 | 746 | 51 |
| 4 | 104,976 | 5,472 | 2,907 | 153 |
| 5 | 1,889,568 | 51,608 | 6,669 | 397 |

Suppose the **whole program** must fit in three updates. Of the 18
possible first instructions, eight preserve enough information.
Only two leave a two-update finish, `X ^= Z` and `Y ^= Z`.

Compare `X ^= Y` with `X ^= Z`. Both are reversible, so both keep
all eight rows distinct. After `X ^= Z` we can finish with `Y ^= Z`
and `X &= Y`. After `X ^= Y` the shortest suffix costs three updates.
The partition tells us which answers we can still distinguish.
[`budget_iff`](../lean/superoptimize/BooleanPrefix.lean) shows why
comparing the returned length with the remaining budget settles
whether **any** suffix fits.

### Where have we seen this byte before?

In a bitmap operation, let X be the destination pixel, Y the source
pixel, and Z a pattern. Use the pattern to choose which source bits
to paint over the destination. We have already written this program.

Windows calls this kind of bitmap transfer `BitBlt`. The
[Windows 3.0 driver guide](https://www.pcjs.org/documents/books/mspl13/win/w3ddkadp/),
sections 14.1 and 14.2, lists all 256 ternary raster operations
(ROP3) on destination D, source S, and pattern P. Look up
[entry `0xca`](https://learn.microsoft.com/en-us/windows/win32/gdi/ternary-raster-operations).
The operation code `0x00ca0749` gives us a specification and a
witness in one word. The upper 16 bits give the truth table.
The lower 16 encode a program for the same function.

Read the guide's `DPSDxax` in reverse Polish notation. Push each
letter D, P, or S on a stack. An `x` combines the top two items by
XOR and an `a` combines them by AND. The first XOR combines S with D,
the AND applies P, and the final XOR puts the masked changes back
into D.

```rust
let (d, s, p) = (0xaa_u8, 0xcc_u8, 0xf0_u8);
let operation = 0x00ca_0749_u32;
let result = d ^ (p & (s ^ d));
assert_eq!(u32::from(result), operation >> 16);
```

[Wine's implementation](https://github.com/wine-mirror/wine/blob/wine-11.0/dlls/winex11.drv/bitblt.c#L382-L383)
uses our three destructive updates for this entry. Other entries can
use a temporary or different operations. [Raymond Chen explains the
Windows encoding](https://devblogs.microsoft.com/oldnewthing/20180528-00/?p=98845).
It can read D twice using an operand template. Indexing the low words
by truth table would take `256 * 2 = 512` bytes. That is a size
calculation for a stack encoding. It tells us neither how Windows
stored the operations nor whether any program was shortest.

The same selector appears in Markku-Juhani O. Saarinen's 2020 draft
[*On RISC-V Logic Optimization for Cryptography*](https://gist.github.com/mjosaarinen/c80e6b2352b77ddaa2e477da43c65f80).
His search ranks expressions for all 256 functions by instruction
count, then depth, then code size with compressed instructions.
Both instruction sets in his table give three operations for
`0xca`. For a more revealing comparison, try row `0x68`, which
accepts exactly two set inputs.

His expression uses the original X and Y twice. The AND tells us
whether both are set and the OR whether either is set. If neither
is set, reject. If just one is set, return Z. If both are set,
return the complement of Z.

```rust
let (x, y, z) = (0xaa_u8, 0xcc_u8, 0xf0_u8);
let both = x & y;
let either = x | y;
assert_eq!(either & (z ^ both), 0x68);
```

Where can we put `both` while we compute `either`? On our machine
the first AND would destroy one of its inputs. Instead start with
the difference. ORing it into Y gives the original OR. The OR and
the difference disagree exactly where both original bits were set,
so one more XOR gives us the AND.

```rust
let (mut x, mut y, z) = (0xaa_u8, 0xcc_u8, 0xf0_u8);
x ^= y;
y |= x;
x ^= y;
assert_eq!((x, y), (0x88, 0xee));

x ^= z;
x &= y;
assert_eq!(x, 0x68);
```

That costs five updates. The [current table proof](../lean/superoptimize/Boolean.lean)
rules out a shorter program in our model. The extra instruction is
the price of recovering a value that the four-operation expression
could keep.

## What changes when we add NOT?

From here on we are experimenting. Allow `X = !X` and `Y = !Y` at a
cost of one update each. The [public Rust API](../rust/superoptimize-core/src/boolean.rs)
and the Lean table theorem above still use the original instruction set.

Every formerly impossible mask now has a program. Its complement has
bit zero clear, so we can get a program for the complement and invert
the result. That gives an upper bound of six. To see whether we can
do better, let the search use NOT anywhere.

| Minimum updates | 0 | 1 | 2 | 3 | 4 | 5 | Impossible |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Original instructions | 1 | 7 | 27 | 66 | 25 | 2 | 128 |
| Also allow NOT | 1 | 8 | 37 | 109 | 86 | 15 | 0 |

Five updates still suffice. One word per answer would take 1 KiB.
Can we fit the new answers in the same 512 bytes?

Four of the 20 instructions leave the destination alone. AND and OR
with oneself do nothing on either register. Remove them from any
program and the result stays the same. Each remaining instruction
fits in four bits. A 32-bit word can hold eight updates. We have to
keep the programs of length five away from those of length four or five.

### Can we pair a function with its complement?

Daniel A. Norton describes a way to halve a raster operation table in
[*Writing Windows Device Drivers*](https://www.bitsavers.org/pdf/microsoft/windows_3.1/Norton_-_Writing_Windows_Device_Drivers_1992.pdf#page=59)
(1992, chapter 3, pp. 48-49). Complementing every answer sends
`f` to `f ^ 0xff`. Store the first 128 operations, and for the
second half read the table backwards and complement the result.
Sometimes this even cancels a final NOT.

Our constraint is different. We want to store **two shortest
programs** in each word. Consider the `0x68` example again. The
[experiment](../tests/solvers/sat-window/src/bin/structure.rs)
computes these lengths with NOT available.

| What do we XOR into `0x68`? | Partner | Updates for each program | Updates in the word |
| --- | --- | --- | ---: |
| All ones (`0xff`) | `0x97` | 5 + 5 | 10 |
| Even parity (`0x69`) | `0x01` | 5 + 3 | 8 |

The complement trick still saves a table entry if we are willing
to invert an answer. It cannot fit both of these five-update
programs in eight slots. Can a single choice of XOR mask make
every pair fit?

### Why even parity works

Pair each function `f` with `f ^ k` for a fixed nonzero byte `k`. This
always makes disjoint pairs. XORing twice gets us back to `f`, and
no function is its own partner. To find out whether the pairs fit,
check just the 15 functions that cost five. Every one of their partners
must cost at most three. Every pair left over costs at most four plus four.

The [experiment](../tests/solvers/sat-window/src/bin/structure.rs)
tries all 255 choices. Exactly two work, `0x69` and `0x97`.
The latter was an expensive *partner* for `0x68` above. Here it is
the *mask* used to choose a partner. We can give the first mask a
name. XOR of the three columns is one when an odd number of inputs
are set. Complementing that column gives **even parity**. Windows
spells this one `PDSxxn`, two XORs followed by a NOT.

```rust
const X: u8 = 0xaa;
const Y: u8 = 0xcc;
const Z: u8 = 0xf0;
const EVEN_PARITY: u8 = !(X ^ Y ^ Z);

// Even parity accepts zero or two set bits. Remove the all-zero row
// and the remaining function accepts exactly two.
let exactly_two = EVEN_PARITY ^ 1;
assert_eq!(exactly_two, 0x68);
assert_eq!(exactly_two ^ EVEN_PARITY, 0x01);
```

The `exactly_two` function costs five updates. Its partner asks whether
all three inputs are zero. Two ORs and a NOT suffice. This example
accounts for one of eight expensive functions that differ from
even parity on exactly one row. XOR removes everything they have
in common with parity and leaves a test for that row.

Here are **all** the partners of the five-update functions. Each hex
value names a whole truth table. We can check the packing argument
by looking up the cost of just these answers.

| Function after XOR with even parity | Masks |
| --- | --- |
| Accept one row | `01`, `02`, `04`, `08`, `10`, `20`, `40`, `80` |
| Reject one row | `fe`, `f7` |
| One particular input differs from the other two | `18`, `24`, `42` |
| The inputs are not all equal | `7e` |
| `z & (x \| y)` | `e0` |

The overflow masks turned up again. Given the three sign bits, addition
overflows when the result sign alone differs. Subtraction overflows
when the left sign alone differs.

To store a pair, put one program at the low end of the word, the
other at the high end, both starting at their respective ends.
Even parity flips bit zero of a truth table, so each pair contains
exactly one even-numbered mask. Use its upper seven bits as the index.

```rust
fn address(mask: u8) -> (usize, bool) {
    const EVEN_PARITY: u8 = !(0xaa ^ 0xcc ^ 0xf0);
    let high = mask & 1 != 0;
    let even = if high { mask ^ EVEN_PARITY } else { mask };
    (usize::from(even >> 1), high)
}

assert_eq!(address(0x68), (52, false));
assert_eq!(address(0x01), (52, true));
```

Where do we stop reading? Start with the input columns and check
whether X already equals the requested mask. If so, the empty program
wins. Otherwise execute one update at a time from the chosen end.
A shortest program cannot reach its answer before its last update.
This gives us a way to omit both length fields in exchange for up to
five updates during decoding. A checker must bound the read and check
the result even when given a damaged table.

This is a packing argument about the data. The experiment checks the
lengths. The current [decoder](../rust/superoptimize-core/src/boolean.rs)
still reads explicit lengths. A paired decoder would need its own
checks of instruction numbering, read direction, and termination.

### Why changing one row can be expensive

Can we explain why those eight functions are so hard? Consider a more
generous machine. Allow every Boolean function of two bits as a gate,
let us keep and reuse every intermediate result, and give ourselves
negations for free. We count only binary gates. A lower bound here
holds for our register programs too.

**For three or more inputs, changing one row of parity or its
complement requires at least `2*n - 2` binary gates**, where `n` is
the number of inputs. We use [gate elimination](https://golovnev.org/papers/limits.pdf#page=2)
as illustrated by Golovnev, Hirsch, Knop, and Kulikov in section 1
for a different function. We will fix one input so that two gates
become unnecessary and the smaller problem still has one exceptional row.

1. **Start with three inputs.** Can three gates suffice? The Rust
   function [`check_defects`](../tests/solvers/sat-window/src/bin/structure.rs)
   keeps the three input columns and appends each gate's output in turn.
   At each step choose two available columns and try all 16 possible
   two-input truth tables. They include projections, constants, and
   negations. Swapping operands just permutes those tables. For every
   result, count the bits where it differs from odd parity. None differ
   in exactly one or seven positions. That covers both choices of parity,
   so we need at least four gates.
2. **Find an input used twice.** For more than three inputs, simplify
   away constant and unary gates. Consider the first gate combining two
   distinct inputs. Fix those two inputs in all four ways and ask which
   function of the remaining inputs we get. There are three answers.
   We get parity, its complement, and one of those with a single row
   changed. If both inputs went only into this gate, its single output
   bit could select at most two answers. At least one input must feed
   another gate directly.
3. **Remove two gates.** Fix that repeated input to its value on the
   exceptional row. Each gate it feeds now has at most one unfixed
   operand, so we can eliminate at least two binary gates. The remaining
   problem still has one exceptional row on one fewer input. Fixing a
   one swaps the two parities, which is why we kept both in the claim.

Working back from three inputs gives `4 + 2*(n - 3) = 2*n - 2`.
This is Schnorr's three-subfunction argument with a stronger base
case. [Savage, *Models of Computation*, section 9.3](https://cs.brown.edu/people/jsavage/book/pdfs/ModelsOfComputation_Chapter9.pdf#page=10)
gives the general criterion in Definition 9.3.1 and derives
`2*n - 3` in Theorem 9.3.2. Starting at four gates instead of three
accounts for the extra gate here.

For even parity with the exception anywhere except row zero, the
all-zero input must produce one. Our AND, OR, and XOR updates cannot
do that alone. We need a NOT as well. For three inputs this explains
why seven of the eight one-row changes to even parity need five updates.
For the exception at row zero the register search supplies the lower
bound of five.

We can meet the bound when the exceptional row is all ones. Keep the
first two bits' parity in X. Accumulate the conjunction of every input
except the first in Y. The OR below can change X only if Y is now one
and X is zero. That requires the original first two bits to be equal,
with the second one set. Thus it flips precisely the all-ones row.

```rust
fn even_except_all(mut x: bool, mut y: bool, rest: &[bool]) -> bool {
    x ^= y;
    for &bit in rest {
        y &= bit;
    }

    x |= y;
    for &bit in rest {
        x ^= bit;
    }
    !x
}

assert!(even_except_all(true, true, &[true]));
assert!(!even_except_all(true, false, &[false]));
```

Each loop stands for one update per read-only input in a fixed-size
program. That gives `1 + (n - 2) + 1 + (n - 2)` binary updates and
one NOT. The argument uses an exhaustive Rust base case and a
pencil-and-paper induction. It is separate from the Lean theorem
for the current table.

### Could we get the same bound without enumerating circuits?

Yes. [Stockmeyer's 1977 work on symmetric functions](https://doi.org/10.1007/BF01683282)
gives another route. We use the recurrence in Knuth, *The Art of
Computer Programming*, volume 4A, section 7.1.2, exercise 80(a).
This deduction is about the generous gate model above, where
negations are free.

Flip the inputs that are zero on the exceptional row. This moves
the exception to all ones. It can also complement parity, which we
can undo by flipping the output. The answer now depends only on the
number of set bits. Write one digit per possible count, starting at
zero. For three inputs, odd parity reads `0101`. Changing the last
answer gives `0100`.

The recurrence has two conditions. The function must differ from
both odd and even parity, and the interior of the string must be
nonconstant. Our last two digits agree, and counts one and two
still have different answers for all `n >= 3`.
Let `a` and `b` be the minimum binary gate counts after deleting the
last or first digit, respectively. These are the restrictions obtained
by fixing one input to zero or one. Let `c` be the cost after deleting
both ends, which fixes one input each way. The recurrence gives a
lower bound of

```text
max(a + 2, b + 2, min(a + 3, b + 3, c + 5))
```

For `0100` the shorter strings are `010` (XOR), `100` (NOR), and
`10` (negation). Their costs are 1, 1, and 0. We get
`max(3, 3, min(4, 4, 5)) = 4`. For larger inputs, deleting the
first digit keeps the changed row. The `b + 2` term gives the same
two gates per extra input as before.

There is a useful distinction for a future Lean proof.
[CslibFrontier's formalization of Schnorr's argument](https://github.com/cslib-community/cslib-frontier/blob/44a410cb45f4ceff66c61d9a20e2fb98549d4acf/CslibFrontier/Computability/Circuit/Boolean/FullBinaryGateElimination.lean#L688-L696)
requires **both** values of every fixed input to preserve membership
in the family. Only **one** does here. The other leaves ordinary
parity. To reuse that induction we would need to allow the choice of
value and supply the stronger three-input base case.

## A fourth input changes what we can compute

Return to the selector. Keep X and Y writable and give the program
two read-only bits Z and W. We still allow NOT. Change just the
condition in the original specification.

```rust
fn select_when_different(x: bool, y: bool, z: bool, w: bool) -> bool {
    if z ^ w { y } else { x }
}

// Pack all 16 answers so we can compare with the register search.
let mut mask = 0_u16;
for row in 0..16 {
    let [x, y, z, w] = [1, 2, 4, 8].map(|bit| row & bit != 0);
    mask |= u16::from(select_when_different(x, y, z, w)) << row;
}
assert_eq!(mask, 0xacca);
```

A Rust compiler can compute `z ^ w` in a temporary. Our little machine
has nowhere obvious to put it. Could a long enough sequence of
instructions do without that temporary?

Try to find the first instruction that could safely lose information.
This lets us rule out every length at once.

### Before the first loss

XORing one register into another is reversible. Repeat the update to
get the old value back. The same is true of NOT. AND and OR with
oneself do nothing. We can throw those away. Self-XOR clears a
register and loses its previous value.

Why must an AND or OR with a different source lose information?
Fix the read-only inputs. Before any loss, the four original pairs
still occupy all four register pairs. A different mutable source can
take the value that forces the result, zero for AND or one for OR,
while the destination can be either bit. Those two rows merge.
For a read-only source choose a setting with that same forcing value.
This value is called the *absorbing value* of the operation.

Until the first loss, every bit in X or Y is therefore an XOR of some
of the original inputs, possibly with a one. Such a function is called
*affine*. For example, `X ^= Y`, then `X ^= Z`, then `X = !X` leaves
`x ^ y ^ z ^ true` in X. Combining two such expressions just cancels
the repeated terms. The coefficients of `x` and `y` cannot depend on
`z` or `w`.

This is the restricted version of [Gadouleau and Riis, section 5.2,
Definition 12 and Theorem 6](https://arxiv.org/pdf/1111.6026#page=19).
They show that binary updates on bits generate exactly the affine
permutations when the whole transformation must be reversible.
They allow any coordinate to receive a function of any two coordinates.
Our updates must overwrite one of their operands, and the controls
stay fixed. We use only one direction of their result. Every
reversible prefix is affine. Which distinctions the **first
irreversible** instruction can erase depends on our particular rules.

Hold `z` and `w` fixed. Before we lose any information, the four
initial pairs `(x, y)` still occupy four different register pairs.
Each mutable register must use one of the three nonconstant parts
`x`, `y`, and `x ^ y`. If both registers used the same part, we
could distinguish at most two pairs. The contribution from the
read-only bits can flip a column but cannot change which pairs it
distinguishes.

Imagine flipping just the destination register immediately before
the first loss. Which original bits would have to change? There are
three possibilities. Call the change `v`. Write `q` for the part
of the other register that depends on `x` and `y`.

| Change `v` in the original inputs | Row number changes by | Only nonconstant XOR of `x` and `y` left unchanged, `q` |
| --- | --- | --- |
| Flip `x` | XOR 1 | `y` |
| Flip `y` | XOR 2 | `x` |
| Flip both | XOR 3 | `x ^ y` |

**The same change works for every setting of Z and W.** For example,
if the other register holds `x ^ y ^ w`, flipping both `x` and `y`
keeps it fixed whether `w` is zero or one. The destination must change
because the transformation so far is reversible.

### Which rows can the first loss merge?

Suppose the next update is `X &= Y`. Where the current Y is zero, the
two possible values of X become indistinguishable. With OR the same
thing happens where Y is one. This is why we cared about the part of
the **other** register that survives a change in the destination.

There are two kinds of source.

- **Mutable source.** The source is `q` XOR some selection of `z`,
  `w`, and a constant. The rows that merge are exactly those where
  `q` equals an affine function of the read-only bits. There are two
  choices for including each of `z`, `w`, and the constant, giving
  eight cases. Switching AND to OR just toggles the constant.
- **Read-only source.** One literal controls the loss. We merge rows
  on `z = 0`, `z = 1`, `w = 0`, or `w = 1`. That gives four cases.

For each of the three changes `v`, we have twelve possible conditions.
Try these **36 cases** before searching for a program. A case survives
only if every pair it would merge needs the same answer.

Two remaining possibilities are already covered. Self-XOR merges
*all* pairs along its change, so a safe erasure must also pass the
test on any subset of them. A program that never loses information
leaves an affine X, which ignores one of the three changes everywhere.

Here is the inner test from the [experiment](../tests/solvers/sat-window/src/bin/structure.rs),
spelled out for a single pair. Now the row number is
`x + 2*y + 4*z + 8*w`. XOR with `v` changes only the low two bits.

```rust
fn same_answer(f: u16, row: usize, v: usize) -> bool {
    let a = (f >> row) & 1;
    let b = (f >> (row ^ v)) & 1;
    a == b
}

// At z = w = 0 we must remember x. At z = 1, w = 0 we need y.
let select = 0xacca;
assert!(!same_answer(select, 0, 1));
assert!(same_answer(select, 4, 1));
assert!(!same_answer(select, 4, 2));
```

### Why the selector is impossible

We can work through this one without running the test.

| `z` | `w` | Required answer | Only change we can safely forget |
| ---: | ---: | --- | --- |
| 0 | 0 | `x` | Flip `y` |
| 1 | 0 | `y` | Flip `x` |
| 0 | 1 | `y` | Flip `x` |
| 1 | 1 | `x` | Flip `y` |

A mutable source takes its absorbing value somewhere in **every**
row of this little table, since `q` takes both values as `x` and `y`
vary. We would need one change that is safe in all four settings.
There is none.

A read-only source fixes just one of `z` and `w`. Either value of the
other input remains possible, so we still have to return `x` in one
setting and `y` in another. Again there is no common change. Finally,
a reversible prefix alone cannot switch the coefficient of `x` from
one to zero according to `z ^ w`.

That exhausts the instruction set. More instructions cannot help.

### Does the test catch every impossible function?

For four inputs we can afford an independent check. Search the whole
graph of register pairs, with **no pruning by the proposed test**.
Record the first depth at which each X appears and keep going until
there are no new pairs. Reaching a depth that produces no new X is
insufficient. New values of Y can still enable new answers later.

| Quantity | Three inputs with NOT | Four inputs with NOT |
| --- | ---: | ---: |
| Rows per function | 8 | 16 |
| Possible functions | 256 | 65,536 |
| Reachable pairs of register columns | 42,016 | 345,747,328 |
| Functions with a program | 256 | 52,960 |
| Functions with no program | 0 | 12,576 |
| Longest minimum program | 5 updates | 10 updates |

The filter and search agreed on each of the 65,536 masks. Matching
totals alone could hide a false acceptance and a false rejection.
The [Rust comparison](../tests/solvers/sat-window/src/bin/structure.rs)
checks each mask separately. This is an exhaustive computation for
the model above. The current Lean proof covers the earlier three-input
instruction set.

Even parity stops working as a universal partner. Take
`y | (z ^ w)`. Clear X with self-XOR, OR in Z, XOR in W, then OR in Y.
That gives us the requested function in four updates. XOR its truth
table with four-input even parity and we get a function that asks
for `!x` when the controls agree and `x ^ y` when they differ.
The first answer can forget only a change in `y`. The second can
forget only a simultaneous change in both bits. The same argument
rules it out. In all, 8,960 reachable functions have unreachable
partners under this pairing.

### A fifth input gives a counterexample

Add a read-only T. Ask for the previous selector when `t` is set,
and just `x` otherwise.

```rust
fn five(x: bool, y: bool, z: bool, w: bool, t: bool) -> bool {
    if t && (z ^ w) { y } else { x }
}

assert!(!five(false, true, true, false, false));
assert!(five(false, true, true, false, true));
```

Now `Y &= T` is a safe first loss. When `t` is zero the answer ignores
`y`. When `t` is one this step changes nothing. The test passes.

Suppose a program existed. Fix T to one throughout. We can delete AND
with one, replace XOR with one by NOT, and implement OR with one by
clearing the destination and inverting it. We would have a legal
four-input program for the impossible selector.

This separates two claims. **Failure proves impossibility. Success
can leave an impossible problem for the suffix.** We could apply the
same test again after fixing some read-only inputs. Even one failing
restriction is enough. A solver looking for a program should also keep
checking the original pairwise condition after each proposed update.

### Can a proof give us the rest of the program?

Imagine giving a SAT solver the prefix `Y &= T` and asking for two
inputs that expose a mistake. With `state` including all registers
still available after the prefix, the query is

```text
admitted(a) && admitted(b) && state(a) == state(b) && want(a) != want(b)
```

Lee, Jiang, Huang, and Mishchenko study this as [functional
dependency](https://people.eecs.berkeley.edu/~alanmi/publications/2007/iccad07_fd.pdf#page=3)
(section 3.1, Theorem 3 and Corollary 1). Their *base functions*
here are the bits of `state`. Give the solver two independent copies
of the inputs. Ask for a one on the first copy and a zero on the
second, with the same base bits. We can always exchange the copies,
so this covers either kind of disagreement.

- **SAT** gives the conflicting rows. For the original selector
  after `X &= Z`, the two rows in the [opening example](#when-may-we-overwrite-an-input)
  are enough to reject that prefix.
- **UNSAT** means some function `h` satisfies `want(a) == h(state(a))`
  for every admitted input. Unreachable states place no constraint
  on `h`. For three live bits we can [choose a shortest completion](#which-rows-can-the-caller-supply)
  by inspecting the existing table. This amounts to enumerating the
  two sets of demands directly.

There is a constructive step here. Split the formula into the
requests for one and zero, sharing just the state bits. From a
suitable refutation, *Craig interpolation* can extract a predicate
on those shared bits that accepts every state from the first request
and rejects every state from the second. That predicate is `h`.

For the five-input example we can write one by hand. After `Y &= T`
the old Y still matters only when T is set. Use the current Y and
check all 32 rows.

```rust
fn recover(x: bool, current_y: bool, z: bool, w: bool, t: bool) -> bool {
    if t && (z ^ w) { current_y } else { x }
}

for row in 0..32 {
    let [x, y, z, w, t] = [1, 2, 4, 8, 16].map(|bit| row & bit != 0);
    let want = if t && (z ^ w) { y } else { x };
    assert_eq!(recover(x, y & t, z, w, t), want);
}
```

The restriction to `t = 1` already proved that no legal suffix
implements this answer. Knowing **what** the suffix must compute
still leaves open **where** to put the intermediate values. The
example uses ordinary Rust. The [SAT checks in this repository](SAT.md)
do not extract interpolants.

## How much work can we avoid?

A truth table for `n` inputs has `2^n` rows. Each row can have either
answer, so there are `2^(2^n)` functions. Four inputs give 65,536
functions. Five give 4,294,967,296. Remembering pairs of columns
squares those counts. Even one bit per possible pair at five inputs
would take `2^64` bits, or 2 EiB.

The first-loss test can tell us something about all those functions
without listing them. Suppose there are `r = n - 2` read-only inputs.
There are still only three possible changes to the writable pair.
For each change we can try `2^r` subsets of the read-only inputs in
an XOR, with or without a constant, or fix one of the `r` inputs to
either value. That gives at most `3 * (2^(r + 1) + 2*r)` cases.

Each case ties together `2^r` disjoint pairs of rows. A mutable source
ties one pair for each setting of the read-only inputs. A read-only
source ties two pairs for half the settings. For each pair, once we
choose the first answer there is only one way to choose the second.
Each equality halves the number of possible truth tables.

For example, six inputs give four read-only bits. A single case
accepts just one table in `2^16`. There are 120 cases. Even counting
overlapping cases repeatedly, the fraction of expressible functions
is at most `120 / 65,536`, **less than 0.184%**. The functions people
actually write may be concentrated in the part we can compute.

### What would another register buy us?

Give the four-input selector a scratch register S. Its initial
contents are unknown, so the first update clears it. After three
updates we have exactly the control bit the original selector needed.

```rust
fn select_with_scratch(mut x: bool, mut y: bool, z: bool, w: bool, mut s: bool) -> bool {
    s ^= s;
    s |= z;
    s ^= w;

    y ^= x;
    y &= s;
    x ^= y;
    x
}

for s in [false, true] {
    assert!(select_with_scratch(false, true, true, false, s));
    assert!(!select_with_scratch(false, true, true, true, s));
}
```

One extra scratch bit actually suffices for *every* Boolean function
of any number of inputs in this model. We can even preserve Y.
[Theorem 6](https://arxiv.org/pdf/1111.6026#page=19) also shows that
one extra cell suffices for arbitrary transformations in the more
permissive machine. We can adapt its idea of matching one assignment
at a time. Here we need just one output and must build the match
without writing to any of the controls.

Fix one assignment of all inputs other than `x`. On those rows only
`x` varies. There are just two answers to read off the truth table.
Build a bit S that is set exactly on this assignment. Then perform
the updates in the matching row below.

| Answers for `x = 0`, `x = 1` | Action on the selected rows | Updates |
| --- | --- | --- |
| `0, 1` | Keep X | None |
| `1, 0` | Invert X | `X ^= S` |
| `1, 1` | Set X | `X \|= S` |
| `0, 0` | Clear X | `S = !S`, then `X &= S` |

To build S, clear it and invert it to get one. For each required one
in the assignment, AND in the corresponding input. For a required
zero we want `s & !bit`. De Morgan's law lets us do that without
overwriting the input or allocating another temporary.

```rust
fn require_zero(mut s: bool, bit: bool) -> bool {
    s = !s;
    s |= bit;
    s = !s;
    s
}

assert!(require_zero(true, false));
assert!(!require_zero(true, true));
```

Repeat for every assignment. The assignments are disjoint, so a row
keeps its original X until its own turn, and every later update leaves
its answer alone. The choice of instructions happens while building
the program. The program itself runs straight through.

Across all assignments, each tested input requires one update half the
time and three the other half. Allow two to initialize S and at most
two to update X, including any inversion of S. We get at most
`(2*n + 2) * 2^(n - 1)` updates. This proves existence and supplies a
finite upper bound. Finding a short program remains a separate problem.

The [scheduling experiment](EXTENSIONS.md) asks how many values must
stay live for a fixed graph, without recomputing a node. Here we can
change the graph and recompute values. A minimum for one question
cannot settle the other.

## What can the caller observe?

A failed optimization can erase a distinction the caller needs.
An authorization bug can reveal a distinction the caller should
never see. Both are questions about **two executions**.

Consider the [status policy](../examples/status.shk). A new request at
tick 20 can see a cancellation. A retry of an earlier request can
still see the cached `Pending` reply at the same tick. A host that
forgets which query it is answering could merge two histories that
need different replies.

Now hold the public queries, clock samples, and grant fixed. Change
only private uploads. The [history theorem](LEAN.md#from-an-answer-to-a-reply)
says the modeled reader must see identical reply bytes, even if the
number of private updates differs. A veto based on a private bit
[could violate this rule](PHILOSOPHY.md#check-the-history-including-what-the-caller-learns)
while granting no additional authority.

| Question | What agrees between two runs? | What must then agree? |
| --- | --- | --- |
| Can a prefix still compute the answer? | Complete live state | Required answer |
| Can the reader distinguish private uploads? | Public history | Observable replies |
| Can a secret influence a modeled execution trace? | Public inputs | Observed branches and memory addresses |

Hunt, Sands, and Stucki give a common language for all three rows in
[*Reconciling Shannon and Scott with a Lattice of Computable
Information*, section 2.1, Proposition 1](https://arxiv.org/pdf/2211.10099#page=6).
Say A reveals at most as much as B if agreement on B implies
agreement on A. Equivalently, we can recover A by applying a
function to B. The [Lean theorem `determines_iff`](../lean/superoptimize/Dependency.lean)
uses a default answer outside the image of B. Read the last column
as A and the middle column as B. For the optimizer this puts a *lower*
bound on what the registers must remember. For the policy it puts an
*upper* bound on what the replies may reveal.

In the last row, the returned **values** can legitimately differ.
The arithmetic check still has to prove the right value for each run.
A search that merges two candidates solely because they compute the
same value could discard the only one with an acceptable trace.
The [selection policy](../superoptimize/policy.shk) filters candidates
by disclosure before comparing costs. In the [RV32IMAC subtraction proof](../lean/superoptimize/README.md#can-we-justify-a-trace-label-from-the-instructions)
the blend's branch can reveal either operand's influence on overflow.
The XOR correction returns the same arithmetic result with an empty
conditional branch trace. The [BINSEC probes](../tests/superoptimize/binsec/)
check specific compiled functions under a trace model. Hardware timing
and the behavior of an arbitrary linked caller require separate evidence.

The observation also depends on where we are in the compiler. Two
machine-code sequences can return the same Rust word while leaving
different values in a [flag the next instruction reads](WITNESSES.md#what-if-the-next-instruction-reads-a-flag).
A constant predicate can agree on all complete inputs while losing
a [missing-input error](WITNESSES.md#what-would-an-optimizer-choose).
Write down the observation before deciding what counts as the same
state.

## What should we precompute?

Small, frequently used problems justify a complete table. Precompute
one witness per answer, prove the bounds once, and let a client supply
the target and the [cost and disclosure policy](../rust/superoptimize/).

Sometimes we should save several witnesses. In [*DAG-Aware AIG
Rewriting*, section 4.1](https://people.eecs.berkeley.edu/~alanmi/courses/2007_290N/papers/synthesis_berkeley_dac06.pdf#page=3),
Mishchenko, Chatterjee, and Brayton precomputed alternative circuits
for small functions and chose among them using the surrounding
graph. A larger replacement can win if some of its gates already
exist. In the [`0x68` example](#where-have-we-seen-this-byte-before),
suppose a bitmap query already produced the intersection and union of
two sets. How many updates does it take to find entries in exactly
two of three sets? The [executable example](../rust/superoptimize-core/README.md#reuse-values-the-caller-already-has)
asks `synthesize_from` to start with `[x & y, x | y, z]`. It finds
the two remaining updates. Starting from the original bitmaps still
costs five in our register model.

For a bigger problem we can still reuse a rule about whole families
of programs. Here is one possible division of work.

1. **Before compilation**, prove a rule for rejecting a prefix. If
   two admitted input rows agree on the complete live state and need
   different results, no deterministic suffix using only that state
   can be correct. [`Determines.before` and `Determines.sample`](../lean/superoptimize/Dependency.lean)
   justify pruning even when the conflict appeared on a sample. A
   successful test on that sample cannot certify the unseen inputs.
2. **During synthesis**, let the search propose the two rows. A checker
   can replay just the prefix on both and evaluate the independent
   specification. Reject a bad prefix and all its extensions. If the
   proposed rows fail to show a conflict, keep searching.
3. **For a winning program**, check the result on every admitted input
   or discharge an equivalent proof obligation. For a claim of
   minimality, also account for every cheaper competitor. A collection
   of good pruning decisions can still leave a missing branch.

This would give [`shikaku-sat`](SAT.md) and a Shikaku checker different
jobs. A solver could find the two rows. A predicate could check the
rows as a [witness](WITNESSES.md#can-an-instruction-be-a-witness) to
failure. The Rust experiment below uses direct enumeration. Adding
such a predicate to the production optimizer and proving the pruning
rule in Lean remain future work.

### Which results belong to this experiment?

Dominance explains which distinctions must survive. Affine
permutations constrain the updates before the first loss. The
two writable inputs, read-only controls, and destructive instructions
let us turn those facts into [36 cases](#which-rows-can-the-first-loss-merge)
and test them against the entire four-input search. The agreement
on four inputs and [failure on five](#a-fifth-input-gives-a-counterexample)
belong to this machine. The [two XOR masks](#why-even-parity-works)
that fit every three-input pair into eight slots also depend on the
encoding and cost model. These results tell us what to expect when
we rerun the experiment. They leave open whether anyone has made
the same observations before.

The useful question for the next instruction is often quite small.
**Which two inputs would we never be able to tell apart again?**

## Reproduce the experiment

From the repository root, run the [Rust experiment](../tests/solvers/sat-window/src/bin/structure.rs)
with the pinned dependencies. The first command checks the three-input
costs, the pairing, the gate bound's base case, and the predictions for
four inputs. It also checks that the five-input counterexample passes
the necessary test.

```sh
cd tests/solvers/sat-window
cargo run --release --locked --bin structure
```

For the independent comparison, run the following from the same
directory. Allow 1.5 GiB for the three bitmaps plus process overhead.
Each holds one bit per pair of 16-bit truth tables.

```sh
cargo run --release --locked --bin structure -- --full
```

The last four lines should read

```text
Reached 345747328 register pairs
Four-input functions by minimum cost [1, 11, 80, 478, 2171, 7211, 14950, 16166, 8842, 2793, 257]
The filter agrees with search for all 65536 masks.
Reachable functions with unreachable parity partners 8960
```

The list starts at cost zero. The last new X appears after ten
updates, but the last new register pair appears after twenty. The
ordinary test run omits this memory-intensive search. To check the
existing table and the independent SAT witnesses instead, follow the
[regeneration instructions](../tests/solvers/sat-window/#reproduce-offline).
