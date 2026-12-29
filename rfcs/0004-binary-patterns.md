# RFC 0004: Destructuring binary data

- Feature name: `binary_patterns`
- Start date: 2026-12-28
- Status: Accepted
- RFC PR: [#49](https://github.com/shikaku-lang/shikaku/pull/49)
- Tracking issue: [#50](https://github.com/shikaku-lang/shikaku/issues/50)

## Summary

**Destructure binary data by describing its layout with types.**
A pattern matches constants, binds unsigned integers, and borrows
byte ranges from one input. Choose the spelling that fits the data.

- A **slice pattern** like `[tag, body @ .., trailer]` takes a
  byte from each end and binds the bytes between them.
- A **bit pattern** like `bits [version: uint<4>, kind: uint<4>]`
  takes one byte apart and binds two four-bit integers.

Both describe the same operation. In `let pattern = input;`, the
pattern says how to read the input. The word `let` introduces the
resulting names. If any part fails to match, the predicate has no
decision. The host supplies the bytes once.

Let's disassemble an ARM64 instruction. Suppose a small file format
puts a one-byte tag and a one-byte trailer around a block of code.
The host supplies one complete frame, including both markers.

```text
01 20 04 00 91 FF
```

Which bytes belong to the code? What does the first instruction do?
Try the [runnable example](../examples/framed-add.shk) in either the
[Lean VM or Rust VM](../docs/BINARY.md#run-the-examples).

```rust
struct Frame {
    wire: [u8; 0..=10],
}

predicate framed_add(f: Frame) {
    let [1, code @ .., 255] = f.wire;
    require add_one(code);
}

predicate add_one(bits: [u8; 0..=8]) {
    let bits [
        rn_lo: uint<3>, rd: uint<5>,
        imm_lo: uint<6>, rn_hi: uint<2>,
        0: uint<1>, sh: uint<1>, imm_hi: uint<6>,
        145: u8,
        next @ ..,
    ] = bits;

    require rd == 0;
    require rn_hi == 0;
    require rn_lo == 1;
    require sh == 0;
    require imm_hi == 0;
    require imm_lo == 1;
}

entry framed_add {
    f.wire = bytes:0;
}
```

The slice pattern checks the markers and passes `20 04 00 91` to
`add_one`. The bit pattern recognizes the 64-bit [AArch64 ADD
immediate encoding][a64]. The requirements select the instruction
`ADD X0, X1, #1`. It adds one to X1 and writes the result to X0.
The remaining view `next` is empty.

Remove the byte `91`. The frame still has both markers, but the code
is only three bytes long. The helper cannot borrow the trailer to
complete the instruction. It has no Boolean result to negate.

Try the [executable model](../lean/CheckBinary.lean) from `lean/`.

```sh
lake env lean -DwarningAsError=true CheckBinary.lean
```

## Motivation

A host can supply a record's tag, length, and contents separately.
[RFC 0001](0001-unsigned-integers.md#binary-patterns-and-lengths)
lets us check integer widths. [RFC 0002](0002-byte-inputs.md#length-evidence-and-selected-views)
lets us bound a byte input. How do we establish that a particular
integer came from those bytes, or that the contents start immediately
after the length field? Today every host decoder has to get that right.

This matters when the party proposing the bytes also proposes their
interpretation. A builder could supply the right register numbers
beside the wrong instruction. A file reader could pass the length
from one record and the contents of its neighbor.

Put the layout in the checked rule. Bind the fields and the remainder
from one view in one step. A successful split establishes where the
values came from. The caller still has to choose the right layout,
and the policy has to say what the values mean.

## Guide-level explanation

### How do we take a byte slice apart?

Start with the frame from the summary. Its first and last bytes have
fixed positions relative to the two ends of the input. The rest has
exactly one possible extent.

```rust
let [1, code @ .., 255] = f.wire;
```

The decimal literals `1` and `255` match the hex bytes `01` and `FF`.
Each takes one byte. The frame holds at most ten bytes, so `code` has
type `[u8; 0..=8]`. For an exact input of six bytes, the same binding
would give `code` the exact type `[u8; 4]`.

| Frame | Borrowed `code` | Result of the slice pattern |
| --- | --- | --- |
| `01 20 04 00 91 FF` | `20 04 00 91` | Four bytes |
| `01 FF FF` | `FF` | Only the last byte is the trailer |
| `01 FF` | Empty | Both markers are present |
| `01` | No binding | Too short for both ends |
| `01 00` | No binding | Wrong trailer |

The pattern never searches for a delimiter. Even `FF` in the middle
is ordinary data. The host must establish the frame boundary.

Sometimes both ends contain several bytes. Suppose a log places a
four-byte header and a two-byte checksum around a payload. We can
name all three views at once and then inspect only the header.

```rust
let [header: [u8; 4], payload @ .., checksum: [u8; 2]] = f.wire;
let [version, flags, _, kind] = header;
```

Here `header` has type `[u8; 4]`, `checksum` has type `[u8; 2]`, and
the ten-byte bound leaves at most four bytes for `payload`. The
underscore consumes one byte without binding it. Writing `..` alone
would discard a variable number of bytes. Borrowing the checksum
establishes its location. A separate rule must check its value.

### How do we bind individual bits?

The [Arm instruction diagram][a64] shows word `0x91000420` with bit
31 on the left. Instruction memory holds the low byte first. Read
the bytes in address order, each from bit 7 down to bit 0. Each row
of the bit pattern in the summary accounts for one byte.

| Byte | Bits in order | Fields | Values |
| --- | --- | --- | --- |
| `20` | `001 00000` | `rn_lo: uint<3>, rd: uint<5>` | Low source bits 1, destination 0 |
| `04` | `000001 00` | `imm_lo: uint<6>, rn_hi: uint<2>` | Low immediate bits 1, high source bits 0 |
| `00` | `0 0 000000` | `0: uint<1>, sh: uint<1>, imm_hi: uint<6>` | Fixed zero, no shift, high immediate bits 0 |
| `91` | `10010001` | `145: u8` | Fixed byte selecting 64-bit ADD with the fixed zero above |

An integer type gives both the number of bits to read and the
range of the result. A five-bit `rd` holds 0 through 31. Writing
`require rd == 32;` is a type error. A literal such as `145: u8`
checks the same eight bits a binding of type `u8` would consume.

The source register number has three low bits and two high bits.
Moving the high part up three places multiplies it by 8. The same
reasoning gives a factor of 64 for the six low immediate bits.

- The source number is `8 * rn_hi + rn_lo`, here `8 * 0 + 1 = 1`.
- The encoded immediate is `64 * imm_hi + imm_lo`, here `64 * 0 + 1 = 1`.
  When `sh` is one, the instruction shifts that value left by 12.

These equations explain the encoding. To check one instruction we
can compare each piece directly. No multiplication or implicit byte
swap is needed in Shikaku. Try `20 05 01 91`, or `ADD X0, X9, #65`.
Both low pieces still equal one. Ignoring either high piece would
lose information.

### When can we negate the result?

Consider calling `add_one` directly on the code between the markers.
The last column applies negation to the call. Assume a present slot
and sufficient budgets.

| Code bytes | Result | Reason | Negated |
| --- | --- | --- | --- |
| `20 04 00 91` | True | `ADD X0, X1, #1`, empty rest | False |
| `20 04 00 91 00 08 00 91` | True | The second ADD remains in `next` | False |
| `24 04 00 91` | False | Writes X4 | True |
| `20 24 00 91` | False | Adds 9 | True |
| `20 04 40 91` | False | Adds 1 shifted left by 12 | True |
| `20 04 00 D1` | Recognition fails | [SUB][sub] in place of ADD | No decision |
| `20 04 00` | Recognition fails | Missing fourth byte | No decision |

A single bit changes `91` to `D1`. Should `!add_one(bits)` accept
`SUB X0, X1, #1`? **No.** A literal in `let`
states which format the caller must supply. A comparison in `require`
states a policy about a recognized value. Only the latter can be
negated. Supplying eleven bytes to `framed_add` fails admission
before either pattern runs.

To ask **whether** a complete instruction has the 64-bit ADD immediate
format, move the fixed bits into the decision. Discard the two bytes
and seven other bits whose values do not affect the answer.

```rust
predicate is_add(bits: [u8; 0..=8]) {
    let bits [
        _: u8, _: u8, fixed: uint<1>, _: uint<7>, op: u8, ..
    ] = bits;
    require fixed == 0;
    require op == 145;
}
```

Now `is_add` returns false for `20 04 00 D1`. Three bytes still fail
recognition. Notice how `bits` works as both the parameter name and
the word introducing the pattern. Only its position after `let` and
before `[` gives it special meaning.

### What if the same bytes are a file record?

Suppose a file format puts a four-bit tag, an eight-bit byte count,
and a four-bit kind before the contents of each record. The caller
supplies one complete record. At most 255 bytes of contents follow
the two-byte header, so the whole input fits in 257 bytes.

```rust
struct Record {
    data: [u8; 0..=257],
}

predicate fits(r: Record) {
    let bits [2: uint<4>, count: u8, kind: uint<4>, body @ ..] = r.data;
    require kind == 4;
    require count == len(body);
}

entry fits {
    r.data = bytes:0;
}
```

Read `20 04 00 91` again. Take the low four bits of `20` and the
high four bits of `04`. Together they give `00`. The count claims
an empty body, yet two bytes remain. Change one bit in the second
byte to get `20 24 00 91`. That change made `add_one` false. Here
it makes `fits` true.

| Input | Count | Body | Result |
| --- | ---: | --- | --- |
| `20 04 00 91` | 0 | `00 91` | False |
| `20 24 00 91` | 2 | `00 91` | True |
| `21 24 00 91` | 18 | `00 91` | False |
| `20 04` | 0 | Empty | True |
| `20` | Incomplete | No binding | Recognition fails |

A field of type `u8` can straddle two bytes. In the third row its
two halves are 1 and 2, giving `0x12`, or 18. The supplied view
determines the actual extent of `body`. A claim of 18 cannot make
the reader take 16 bytes from the next record.

### Where does the next field start?

In [Shikaku bytecode](../docs/GRAMMAR.md#bytecode), `02 07` loads
word slot 7. Check that a load from slot 0 precedes it. The helper
receives only the bytes after the first instruction.

```rust
predicate loads_seven(code: [u8; 0..=2]) {
    let [2, index] = code;
    require index == 7;
}

predicate two_loads(code: [u8; 0..=4]) {
    let [2, first, next @ ..] = code;
    require first == 0;
    require loads_seven(next);
}
```

On `02 00 02 07` the first split takes two bytes. The second pattern
has no remainder, so it requires exactly two more. On `02 00` the
first split binds an empty suffix. The second cannot reuse bytes 0
and 1. Even `!loads_seven(next)` has no decision. These examples
start at an instruction boundary inside a stream. Two loads alone
would not form a valid Shikaku program.

### Can we run a pattern backwards?

Fix the tag at 2, the kind at 4, and the body at `00 91`. The length
requirement forces the count to 2. Writing those fields at their
declared widths gives exactly `20 24 00 91`. Adding a requirement
that the count be 3 leaves no witness. Fixing only the length leaves
many possible bodies.

The same reasoning lets a builder propose a replacement instruction
as raw bytes. The [disassembly examples](#disassembly-as-a-case-study)
work through that construction and test the design against fixed
and variable-length instruction sets.

## Reference-level explanation

### One operation, two pattern forms

See the [named grammar](../docs/GRAMMAR.md#named-policies) for the full syntax.
Insert zero or more `bindingStmt` items before the first requirement
in a predicate. A helper may accept byte parameters. The entry keeps
its record and enum parameters.

```ebnf
bindingStmt = "let", binaryPattern, "=", operand, ";" ;
binaryPattern = slicePattern | bitPattern ;
slicePattern = "[", [ items ], "]" ;
bitPattern  = "bits", "[", [ items ], "]" ;
items       = item, { ",", item }, [ "," ] ;
item        = ".." | name, "@", ".."
            | (name | literal), [ ":", unsigned ]
            | name, ":", exactBytes ;
unsigned    = "uint", "<", (literal | name), ">" | "u8" | "u16" | "u32" | "u64" ;
exactBytes  = "[", octet, ";", (literal | name), "]" ;
call        = name, "(", operand, { ",", operand }, [ "," ], ")" ;
length      = "len", "(", operand, [ "," ], ")" ;
byteTest    = "bytes_equal", "(", operand, ",", operand, [ "," ], ")" ;
```

Treat `let` and `bits` as contextual keywords. Recognize the token
sequences `let [` and `let bits [` at the beginning of a binding.
Keep both names available everywhere else, including `bits(x)`,
`f.bits`, and `let [bits, ..] = f.wire;`. In a capture position only,
`_` discards a value. The two dots in `..` must be adjacent. The
existing byte contract `0..=N` keeps its meaning.

The right side must name a byte field, a byte parameter, or a byte
view bound earlier. Resolve it before introducing all new names
together. A binding cannot repeat a name or shadow a live binder or
parameter. In `let bits [hi: uint<4>, lo: uint<4>] = bits;` the
only new names are `hi` and `lo`. In `let [bits, ..] = bits;` the
first `bits` would rebind the parameter, so reject it. Repeated
discards are legal.

- In a slice pattern, a bare name, decimal literal, or `_` consumes
  one byte. An explicit integer type must be `u8` or `uint<8>`.
  Reject both `[256]` and `[256: u8]` at compile time. Patterns
  `[x, y]` and `bits [x: u8, y: u8]` mean the same thing.
- In a bit pattern, each integer field requires an explicit unsigned
  type. Use RFC 0001's widths and aliases. A field of type `uint<W>`
  consumes exactly W bits, where `1 <= W <= 64`. For a literal V
  require `0 <= V < 2^W`. Reject `8: uint<3>` without truncation.
  A binding yields a plain integer of the specified width. It cannot
  construct a nominal wrapper, an ID, or a Boolean. In either pattern
  allow integer bindings wherever an unsigned arm payload is legal,
  including sums and bit tests. Apply the same rules for resolving
  `contains_bits` and `intersects_bits`.
- In either pattern, `part: [u8; K]` borrows exactly K bytes starting
  at a byte boundary. Even `[u8; 1]` remains a view. A plain `u8`
  produces an integer. An exact span never takes its length from a
  decoded field.
- Allow at most one rest. Write `name @ ..` to borrow it, or `..` or
  `_ @ ..` to ignore it. Either side can be empty. The fixed parts
  on each side must occupy whole bytes independently. Reject
  `bits [op: uint<3>, rest @ .., tail: uint<5>]` even though the
  widths sum to eight. To finish a byte explicitly, write
  `bits [op: uint<3>, _: uint<5>, rest @ ..]`.
- Without a rest, require an exact match of the whole view and a
  whole number of bytes. Both `[]` and `bits []` recognize only the
  empty view. Both `[..]` and `bits [..]` accept any admitted view.

### What type does the middle have?

Resolve all widths and spans from literals or constant parameters.
Use checked arithmetic for offsets, sums, and unit conversions.
Keep byte counts separate from partial bits to avoid multiplying
a whole input bound by eight.

Let P and S be the lengths in bytes before and after the rest.
Without a rest put the entire layout in P and set S to zero.
Compute `K = P + S`. For an input bound N reject `K > N`. An exact
input with no rest also requires `K = N`.

| Input type | Type of the named rest |
| --- | --- |
| `[u8; N]` | `[u8; N - K]` |
| `[u8; 0..=N]` | `[u8; 0..=N - K]` |

The compiler calculates the differences after substitution. Source
bounds remain literals or parameters. A fixed span has its declared
exact type even when the enclosing view has a variable length.

As in [generic declarations](../docs/GRAMMAR.md#generic-declarations),
check the body for every permitted substitution. For example,
`let [x, ..] = data;` on `[u8; N]` fails to type-check because N
could be zero. Borrowing `[u8; N]` from the same input works even
at zero. Check field widths, literal ranges, and byte alignment for
all substitutions too. A lone `uint<W>` need not end at a byte
boundary for every legal W, so it cannot stand alone as a pattern.

The last three grammar rules replace their existing counterparts.
Pass a byte field, parameter, or borrowed view to a byte parameter
with the same exact or bounded type, preserving the actual length.
Other arguments still require whole record or enum parameters.
Resolve `len` on a byte view and `bytes_equal` on two byte views as
built-ins. Reject helper declarations with those names and matching
byte signatures. Preserve calls on whole records, expansion limits,
and the nonrecursive call graph. Refresh locals at each expansion.
No pattern adds a host slot.

### What does a split prove?

Let n be the actual number of bytes in the **current view**. With
a rest, require `K <= n`. Without one, require `K = n`. Check length
before reading, subtracting, or taking a subslice. Split the view at
P, then reserve the last S bytes of the remainder. Using half-open
ranges gives the following partition.

| Part | Range in the current view | Length in bytes |
| --- | --- | --- |
| Fixed prefix | `[0, P)` | P |
| Rest | `[P, n - S)` | n - K |
| Fixed suffix | `[n - S, n)` | S |

Since `P + S <= n`, we have `P <= n - S`. The ends cannot overlap.
At equality the middle is present and empty. Any further split of
that middle uses `n - K` as its input length and cannot reach either
end. With no rest the empty middle introduces no binding.

Read each fixed part in increasing address order and each byte
from bit 7 down to bit 0. For each integer, start at zero and
append each bit b by replacing the value v with `2 * v + b`. After
j bits, `v < 2^j`. Even the last step of a 64-bit field fits a word.
Widths 4, 8, and 4 on `AB CD` therefore give 10, 188, and 13.

Check all literal fields against their extracted values. Success
requires the length condition and every literal on both ends. A
discard still contributes its width. Failure supplies no bindings.

For example, on an input of exactly two bytes, the slice pattern
`[x, y]` and the bit pattern `bits [x: u8, y: u8]` always succeed
with the same bindings. Refining the second field to
`bits [x: u8, hi: uint<4>, lo: uint<4>]` leaves x unchanged and
gives `y = 16 * hi + lo`. The factor 16 comes from the four low
bits. All three patterns consume exactly the same bytes.

### Which failures can a policy negate?

1. Reject ill-typed programs and unsupported encodings during validation.
2. Enforce the program's resource budgets, slot requirements, and
   [entry contracts](../docs/GRAMMAR.md#validation-and-budget) on one
   stable snapshot. Preserve admission for every declared byte slot.
3. Recognize every expanded binding, including unused fields and
   helpers under negation, alternatives, or inactive match arms. Check
   lengths before literal bits. A failed binding anywhere yields one
   recognition error and no Boolean. No partial bindings escape.
4. Only then evaluate the ordinary predicate. Negation changes this
   decision alone. Both an error and a false result must withhold the
   requested action. A recognition error makes no claim about whether
   a different instruction set or format would accept those bytes.

Each fixed field has a known offset from the start or end of its
current view. The actual length determines where the suffix begins.
Length checks can run before any field reads. Literal checks depend
on content, so checking lengths alone is unsound. Replacing a literal
with a comparison moves a condition from step 3 to step 4.

### Core spelling

Here is the [core spelling](../examples/framed-add.core.shk) of
`framed_add`. The outer split
takes two markers from slot zero and binds the middle as `view:0`.
The inner split takes the first instruction from that view and binds
the suffix as `view:1`. The first six integer bindings are `rn_lo`,
`rd`, `imm_lo`, `rn_hi`, `sh`, and `imm_hi`, in that order.

```text
(bounded bytes:0 const:10)
(split bytes:0
  ((const:1 const:8))
  (rest view:0 ((const:255 const:8)))
  (split view:0
    ((bits:0 const:3) (bits:1 const:5)
     (bits:2 const:6) (bits:3 const:2)
     (const:0 const:1) (bits:4 const:1) (bits:5 const:6)
     (const:145 const:8))
    (rest view:1 ())
    (and (eq.word bits:1 const:0)
      (and (eq.word bits:3 const:0)
        (and (eq.word bits:0 const:1)
          (and (eq.word bits:4 const:0)
            (and (eq.word bits:5 const:0) (eq.word bits:2 const:1))))))))
```

A `split` takes a source view, a list of prefix fields, a rest
specification, and a Boolean body. Write `end` for an exact match
or `(rest view:i (...))` for a middle followed by a list of suffix
fields. Each list is in memory order.

- Pair a fresh `bits:i`, a literal `const:v`, or a discard `_` with
  its bit width `const:w`. Use `(take view:i const:k)` to borrow a
  fixed span of k bytes. Use `_` in place of any fresh view index
  to discard the span or the rest.
- The two local index spaces use the core `literal` rule and are
  separate from host slots. Reject unbound references and rebinding
  a live index. Contracts can name only host slots. A fresh binding
  scopes over the body of its split.
- Use `view:i` for a byte operand and `bits:i` for an unsigned scalar.
  Preserve widths for literal checks. Collect all recognition
  obligations through every Boolean connective. Both surface forms
  must preserve binding order, requirement grouping, and charges.

### What does the VM need?

The [marker `02` VM](../lean/Shikaku/ByteVM.lean)
can load a view, take its length, and compare whole views. With one
slot, `20 04 00 91` and `24 04 00 91` have the same length and both
compare equal to themselves. No sequence of those tests can implement
`add_one`.

One possible lowering describes every view by its original slot
and two checked endpoints. Each endpoint is relative to the start
or end of that slot. Validate the split against the current endpoints
before deriving any narrower view. Another design keeps derived views
on the operand stack. The [implementation](../docs/DESIGN.md#binary-patterns)
retains each borrowed view in a fixed local table so that later uses
can share the bounds without consuming operand stack space. The
validator must establish the following bounds from the program alone.

- Reserve a length check for every split, including an empty one.
  For a field of width `W` starting `r` bits into an octet, reserve
  `ceil((r + W) / 8)` byte reads. The maximum is nine, since `r <= 7`
  and `W <= 64`. Sum over literal checks and projections, counting
  repeated reads and overlaps. A simple implementation can reserve
  every field once and retain the bound values if it accounts for
  their storage. A backend that rereads a field must budget each use.
- For `framed_add`, reserve two split checks and ten byte reads under
  that strategy. The two markers and eight instruction fields each
  fit within one byte. This reads six distinct bytes. A borrowed span
  costs a descriptor and bounds checks. It needs no copy. A discard
  contributes to the length check even if its value is never read.
  A 64-bit field at a four-bit offset tests the nine-byte boundary.
- For each view equality preserve [RFC 0002's pair charge](0002-byte-inputs.md#charge-for-the-bytes-compared)
  using the smaller of the two **remaining** length bounds. Reserve
  across all arms. Reject overflow in any extent or charge.
- Bound the expanded work, live temporaries, and operand stack. Never
  allocate in proportion to a declared input bound. Keep the existing
  32-operand and 1,024-instruction limits for existing formats. A
  backend needs a validated accounting rule and an explicit interface
  for the new costs before it can admit these programs.

A host must identify the byte range under review, choose the layout,
and keep that range stable through use. Never let an untrusted producer
choose how much of its output the verifier checks. Use an exact
pattern at the outer boundary or check the entire suffix when the
decision covers the whole object. A prefix match says nothing about
the remaining bytes.

### How to check the design

[CheckBinary.lean](../lean/CheckBinary.lean) exercises the [reference
model](../lean/Shikaku/Binary.lean) using lists of bits and natural
numbers. It runs without an ISA package.

- `Splits` specifies a read by writing the fields at their widths and
  appending the suffix. `split` independently takes successive prefixes.
  `sound` and `complete` connect the two directions. `unique` fixes the
  result and `unique_input` fixes the input given the fields and suffix.
- `succeeds` and `exact_iff` give the length conditions for the underlying
  split before checking literals. `compose` covers sequential splits,
  including failure. `byte_suffix` ties an aligned remainder to the
  original byte suffix.
- `cut_isSome_iff` checks when the fixed ends fit. `cut_eq_some_iff`
  proves that their lengths and the original bytes determine the
  entire partition. `cut_length` proves the exact and bounded rest
  length rules, including an empty middle.
- `A64.framedAdd` checks the nested example. `A64.addOne` and
  `A64.isAdd` distinguish format errors from negative decisions.
  `A64.add_three` fixes the bits of one proposed replacement.
- `recordFits` exercises the file example. The reconstruction check
  fixes the fields and suffix and recovers the original bit string.
- `Asr.split_encode` recovers the six fields and any untouched suffix
  from a numeric encoder. `Asr.decode_encode` covers all 8 x 8 x 32
  encodings, including the special count. `Asr.counts_iff` proves that
  the four count requirements accept exactly the capped sum of the
  effective counts. `Asr.replaces_iff` connects all three encoded
  instructions to that count condition and the four register equalities,
  including cases where the proposed data flow is wrong. The model
  includes positive and negative examples for this rule.

For another check, enumerate the 2,048 combinations of source `s`,
destination `d`, and raw count `n`. Feed byte pairs
`(136 + 16 * s + d, 160 + n)` to the pi32v2 build of LLVM's
`llvm-mc --disassemble --triple=pi32v2-unknown-none`. LLVM 23.1.8
agreed on all register numbers and effective counts in this experiment.
This comparison tests the layout against another decoder. It cannot
establish the processor's behavior.

For [construction](../docs/WITNESSES.md#evaluating-a-language-feature),
derive the field constraints once from the layout. For each request
the builder solves the remaining equalities and writes the fields
and suffix. The verifier checks one supplied byte string. Construction
stays outside the VM. Fixing only a prefix leaves many possible
suffixes, so uniqueness requires fixing them too.

The [implementation proofs](../docs/AUDIT.md#check-binary-patterns)
relate extraction to the model, preserve the checked splits through
assembly, and account for admission, recognition, and the decision.
[Frontend tests](../lean/CheckNamedPatterns.lean) cover generic
substitutions, inactive arms, and unused bindings. Compare the [compiled
examples](../lean/CheckPatterns.lean) with the [Rust cases](../rust/tests/binary_patterns.rs).
The [byte compiler proof](../lean/Shikaku/ByteCorrect.lean) connects
the checked Boolean body to the Lean VM, including the guards and
captured views. General proofs of elaboration and Rust equivalence
remain open.

## Drawbacks

Adding one structural binding to a helper can invalidate callers
that use it in a disjunction. A diagnostic should point to both
the failing binding and its caller. Splitting fields in memory order
also makes some little-endian instruction diagrams awkward to transcribe.
The A64 example shows the price of that choice.

## Rationale and alternatives

Why use `let` for a pattern that can fail? The spelling should look
familiar to a Rust reader. [Rust requires an `else`][rust-let] for a
refutable `let` pattern. In Shikaku there is only one way to handle
failure here. Recognition stops before the policy can decide. This
follows the [Erlang match operator][erlang-match], where a mismatch
also prevents execution from continuing normally. Shikaku reports
a recognition error to the host. No exception handler, fallback
expression, or general assignment statement is needed.

- **Keep decoding in the host.** Existing parsers already cover
  many formats. This works if the host decoder is trusted or its output
  is independently checked against the exact bytes. It leaves that
  obligation with each embedding.
- **Make every mismatch false.** Then a truncated instruction passes
  a negated classifier. Returning a padded field would invent bytes.
  The proposed distinction lets the author choose which complete
  inputs to classify by moving a tag into `require`.
- **Start with a general pattern match.** Ordered alternatives make
  instruction selection convenient. They also introduce precedence,
  overlap, fallback, and failure questions. A fixed split has one
  partition for each input length and no backtracking.
- **Read whole words in target order.** This makes A64 diagrams easier.
  Thumb instructions can require two individually ordered halfwords.
  Reversing the entire four-byte window would swap those halfwords.
  Memory order supplies one unambiguous starting point.

## Prior art

[Erlang bit syntax][erlang] lets one pattern mix constants, fields
of different widths, and a trailing binary. Here an existing Shikaku
type gives a field its width. One rest can sit between fixed ends.
A decoded value cannot determine the next field's width.

### What can we borrow from Rust?

Several proposals approached this problem from different directions.
The PR numbers below identify design discussions. In particular,
Rust's [slice patterns][rust] support `body @ ..`. The typed spans
and bit fields in this proposal are Shikaku syntax.

- [Rust RFC PR #29][bitranges] proposed matching on a projection of
  an integer. It cites Erlang's IPv4 example. A [Game Boy Advance
  emulator example][gba] shows why the projected type matters.
  Mask a word down to two bits and the result can still have type
  `u32`. Bind a `uint<2>` and four values cover the entire type.
  That gives a future exhaustiveness checker a useful bound.
- [PR #101][spans] proposed borrowing multiple fixed spans in one
  pattern. We take that idea for the header and checksum. The
  [accepted subslice RFC][subslice] supplies the familiar `@ ..`
  notation. As with Rust arrays, knowing the exact input length lets
  us keep an exact length for the rest. Shikaku can also propagate
  a maximum length when the input length varies.
- [PR #205][bitdata1] and [PR #327][bitdata2] explored bit-data
  types. The latter explicitly motivates the feature with x86
  disassembly. It combines fixed tags and named fields in layouts
  of equal width, and permits overlapping interpretations. A caller
  here selects one layout. If we add selection among several, we
  will need a rule for overlap.
- The [2016 bit-data discussion][revive] and [2018 binary patterns
  pre-RFC][binary] put matching in the foreground. The file example
  borrows the idea that a field may cross byte boundaries. Using
  `uint<W>` also removes a choice between the width on the wire and
  a larger integer type to hold the field.
- The bitfield proposals [#1449][bf1], [#3064][bf2], and [#3113][bf3]
  explore representing fields inside a stored value, including C
  interoperability. Field widths are the common idea. For a wire
  format we can specify byte and bit order once for all hosts. We
  need no rules for struct padding, alignment in memory, taking a
  reference to part of a word, or updating a shared storage unit.

### What does a disassembler add?

[LNSym's AArch64 decoder][lnsym] applies `match_bv` to an instruction
word. [NoCompiler's RV64 fetch][fetch] reads bytes and decides the
width before its [decoder][decode] extracts fields and assembles
immediates. Its [assembly text check][assembly] separately compares
reassembled code and relocations. [BINSEC][binsec] lifts machine
instructions into an intermediate language for analysis. A split gives
us fields. Proving a rewrite or analyzing an execution also requires a
model for the instructions that use those fields.

## Decision

[Accepted in #49](https://github.com/shikaku-lang/shikaku/pull/49#issuecomment-8173300815).
A mismatched literal prevents a decision. A caller who wants to
negate the comparison can bind the field and compare it explicitly.
For example, the ADD pattern fails to recognize `20 04 00 D1` even
when the call is negated.

[Marker `03`](../docs/GRAMMAR.md#split-encoding) records the splits
ahead of the existing decision stream. The Lean and Rust VMs budget
steps, byte pairs, and field reads separately. Scalar code generation
and the C interface reject this format. Existing programs retain their
markers and costs. Track release decisions in [#50](https://github.com/shikaku-lang/shikaku/issues/50).

## Future possibilities

### What could determine the next field?

A file parser might need to take exactly the number of bytes named
in a length field and pass the rest to a second parser. That needs
a checked subview confined to the current input. The file example
above compares lengths and takes the whole remainder.

A subsequent proposal could select a layout from a fixed prefix with
disjoint cases, an explicit unsupported outcome, and a validated bound
on the selected path. Other useful extensions include concatenating
fragments, sign extension, bounded variable-length integers, and
checked construction from the same layout. Preserve the original
encoding when byte identity matters. Two legal encodings of the same
Wasm integer already defeat a universal round trip through values alone.

### Can we tell when two layouts overlap?

Consider two four-bit tags. Use an underscore here for one unconstrained
bit in a diagram. The layouts `10__` and `1_1_` both accept `1010`.
The layouts `10__` and `11__` disagree on the second bit and can
never match the same input.

A compiler could compute a mask M for each equal-width layout with a
one at every literal position, and a value V holding the expected bits.
Only positions fixed by both layouts can disagree. XOR identifies
differences, so the layouts overlap exactly when
`(V1 xor V2) & M1 & M2 == 0`. If that value is zero, choose the
specified bits from each layout and fill all unspecified bits with
zeros to construct an example. This test covers literal constraints
alone. Additional requirements may exclude the example.

A shorter spelling for a sequence of literal bytes, as suggested in
the [binary patterns discussion][binary], could also help with file
signatures. A compiler could expand a byte string into the same
individual literals as `[0, 97, 115, 109, rest @ ..]` for a Wasm
header. Neither idea requires a new form of runtime search.

### Could the compiler compile itself?

Start with a smaller question. Given a predicate and a native code
sequence, does the sequence implement that predicate? The native bytes
are a witness. Binary patterns let a checker read the exact bytes that
will run. [RFC 0003](0003-rule-derived-emission.md) already asks how to
obtain a compiler from rules for a correct translation.

The useful theorem quantifies over **every** source program and
candidate image. If the checker accepts that pair under a given
contract, running the image under that contract implements the
program. Prove the implication once. For each translation, run the
checker on the actual pair. The search procedure can change without
changing the theorem as long as its results pass the same check.

Suppose a future Shikaku program expresses that translation relation
and we can derive a bounded builder for it. Apply the builder to the
checker first. An independently built checker must verify the resulting
code before we use the native checker to validate more translations.
Then try the builder's own implementation as input. A native compiler
that can rebuild itself would be a useful milestone.

Rebuilding identical bytes tests reproducibility. To establish correctness
we still need to relate source evaluation to target execution, including
admission failures, resource bounds, and the calling convention. To
cover a native executable we also need to account for code placement,
relocations, data, and the entry point. A decoder cannot justify its
own translation by accepting its own output.

## Disassembly as a case study

To check machine code, fix an instruction boundary, the target, and
its execution mode. Check the bytes that will actually run. Linking,
relocation, or patching may change those bytes. An assembler separately
handles mnemonics, labels, and directives.

### Could the instruction itself be a witness?

Take the ADD from the summary and follow it with a second ADD.

| Address relative to entry | Bytes | Instruction |
| --- | --- | --- |
| 0 | `20 04 00 91` | `ADD X0, X1, #1` |
| 4 | `00 08 00 91` | `ADD X0, X0, #2` |

Suppose we observe the registers and flags at corresponding exits.
Execution enters at the first instruction and nothing observes the
intermediate state. These ADDs leave the condition flags alone.
Adding 1 and then 2 to X1 gives the same X0 as adding 3 once,
including wraparound modulo 2^64.

Ask a builder for a single unshifted ADD with those operands. The
source and destination give `20` again. The immediate 3 goes into
the top six bits of the next byte, contributing 3 x 4 = 12. Neither
high part contributes anything. The remaining bytes are `00 91`.
The answer is **`20 0C 00 91`**, or `ADD X0, X1, #3`.

The builder can submit those four bytes to an exact pattern with
`imm_lo == 3`. The type and field constraints fix the encoding.
That statement is much narrower than a proof that a rewrite preserves
behavior. For instance, a branch to the second instruction would
break the argument. Minimality would also require a candidate space,
a cost, and a reason every cheaper candidate fails.

### When does a shorter sequence change a flag?

Consider a 16-bit [pi32v2 arithmetic right shift][pi], or ASR.
In memory order the two bytes have the layout `1sss1ddd 101nnnnn`.
The three-bit fields s and d name the source and destination. The
five-bit count n encodes values 1 through 31 directly and 32 as zero.
The three fixed bits 101 have decimal value 5.

Give the checker two original ASRs in `before` and one proposed ASR
in `after`. Here is the [runnable policy](../superoptimize/pi32v2/asr-bytes.shk).

```rust
struct Rewrite {
    before: [u8; 4],
    after: [u8; 2],
}

predicate replaces(r: Rewrite) {
    let bits [
        1: uint<1>, src: uint<3>, 1: uint<1>, tmp: uint<3>,
        5: uint<3>, a: uint<5>, second @ ..,
    ] = r.before;
    let bits [
        1: uint<1>, read: uint<3>, 1: uint<1>, dst: uint<3>,
        5: uint<3>, b: uint<5>,
    ] = second;
    let bits [
        1: uint<1>, input: uint<3>, 1: uint<1>, output: uint<3>,
        5: uint<3>, c: uint<5>,
    ] = r.after;

    // The second shift consumes and overwrites the first result.
    require read == tmp;
    require dst == tmp;
    require input == src;
    require output == dst;

    // A zero field means 32. After at least 32 shifts, the result
    // consists of sign bits and carry holds the sign bit too.
    require a != 0 || c == 0;
    require b != 0 || c == 0;

    // Below 32 the sum is exact. At or above 32 encode zero.
    require a + b == c || c == 0;
    require c != 0 || a == 0 || b == 0 || 32 <= a + b;
}

entry replaces {
    r.before = bytes:0;
    r.after = bytes:1;
}
```

Start with `8B A7 BB A1`. The first instruction writes r3 from r0.
The second reads and overwrites r3. The register equalities fix the
candidate's first byte to `8B`. The count is 7 + 1 = 8, so the high
byte is 5 x 32 + 8 = 168, or `A8`. The witness is **`8B A8`**.
A second requirement that the candidate write r4 leaves no witness.

Now try `88 BF 88 A1`. A shift by 31 already fills the register with
copies of its sign bit. Why does the checker reject `88 BF` here?
For input `0x4000_0000`, both return zero. The shift by 31 copies bit
30 into carry, setting it. The extra shift copies the sign into carry,
clearing it. Only a shift by 32, encoded as `88 A0`, preserves both
results in one ASR.

The rule checks a sufficient condition for this instruction family.
The [Lean experiment](../lean/CheckBinary.lean) proves the relation
between the encoded counts and the capped sum. An equivalence theorem
also needs instruction semantics, a choice of observable state, and
a correspondence between the two exits. A jump into the second
instruction alone would invalidate this use of the rule.

### What about other instruction sets?

A disassembler answers several questions in order. Where can an
instruction start? How many bytes belong to it? Which fields do those
bytes contain? What do the fields mean in this execution mode? This
proposal answers the third question and can check a proposed answer
to the second.

#### One stream, two valid disassemblies

Consider `48 83 C0 FF` in [Intel's instruction format][intel].

| Execution mode | First instruction | Bytes left |
| --- | --- | --- |
| 32-bit | `48` is `DEC EAX` | `83 C0 FF`, or `ADD EAX, -1` |
| 64-bit | `48` is a REX.W prefix, so the four bytes say `ADD RAX, -1` | None |

Both readings start at the same byte. No pattern can deduce the
intended mode from these bytes alone. The entry contract must fix it,
or the host must establish it independently of the proposed witness.
An immediate field of `FF` binds 255. Sign extension belongs to the
selected instruction's semantics.

In 64-bit mode the following pattern checks that particular four-byte
form and exposes the register number and raw immediate. The fixed
`3` selects register addressing. The fixed three-bit zero selects ADD.

```rust
let bits [
    72: u8, 131: u8,
    3: uint<2>, 0: uint<3>, reg: uint<3>, imm: u8,
] = code;
```

#### Which layouts fit?

Use these examples to test the design of future decoders. All hex
bytes are in memory order. The Arm examples use little-endian code.

| Family | Test input | What a decoder must do beyond a fixed split |
| --- | --- | --- |
| [pi32v2][pi] | `8B A0` | Establish the boundary and interpret count zero as 32. The example covers one 16-bit form. |
| [Arm A32 and A64][arm] | `01 00 81 E2` is A32 `ADD R0, R1, #1`. The A64 example above uses another layout. | Fix the instruction set, check reserved combinations, and interpret register fields in context. |
| [Thumb and Thumb-2][thumb] | `C8 11` is `ASRS R0, R1, #7`. `00 BF` is `NOP`. `AF F3 00 80` is `NOP.W`. | Inspect bits 15 through 11 of the first halfword. Values 29, 30, and 31 need a second halfword. Keep the halfwords in fetch order and check availability in the selected profile. |
| [RV32 and RV64 with C][rv] | `01 00` is `C.NOP`. `E3 8E 20 FE` is `BEQ x1, x2` with displacement -4. | In the 16/32-bit subset, low bits other than `11` select compressed space. If the low five bits are all ones, reject the longer form. Otherwise `11` selects four bytes. Check XLEN and extensions. |
| [x86 and x86-64][intel] | `48 83 C0 FF` | Use mode and prefixes, select an opcode map, then account for ModR/M, any SIB, displacement, and immediates within the 15-byte limit. |
| [WebAssembly][wasm] | `41 7F` and `41 FF 7F` both encode `i32.const -1`. `20 7F` encodes `local.get 127`. | The opcode chooses signed or unsigned [LEB128][leb]. Bound an N-bit integer by `ceil(N / 7)` bytes and check the final unused bits. Preserve the span to reproduce a nonminimal encoding. |
| [Shikaku](../docs/GRAMMAR.md#bytecode) | `04 FF` encodes 255. `0E 00 00 01 00 00 00 00 00 00` encodes 256. | The wide form takes eight more little-endian bytes. Reject values below 256 in that form. Validation must still check the program header, operands, and stack. |

Two details constrain the next design.

- In a [RISC-V branch][rv-imm], concatenate word bits 31, 7, 30 through
  25, 11 through 8, and a final zero. Sign-extend the resulting 13
  bits once. The displacement is relative to the branch's address.
  A field can cross a byte today in the model. Reordering fragments
  and checking an address require additional rules.
- On `00 BF` a Thumb decoder must succeed without reading a third
  byte. On `AF F3` alone it must report a missing halfword. Writing
  `short(s) || long(s)` cannot implement that decision. Shikaku
  evaluates both sides. A later dispatch operation would need to
  establish a length from a bounded prefix **before** borrowing the
  selected instruction. Reject unsupported encodings, ambiguous
  choices, and incomplete inputs without silently resynchronizing.

[pi]: https://github.com/fm1-rust/pi32v2-lean/blob/c80da73d30c256c00bb8a64132cbb29ab9d66558/Pi32v2.lean
[arm]: https://developer.arm.com/-/media/Arm%20Developer%20Community/PDF/Learn%20the%20Architecture/Armv8-A%20Instruction%20Set%20Architecture.pdf
[a64]: https://support.arm.com/documentation/ddi0602/2023-06/Base-Instructions/ADD--immediate---Add--immediate--
[thumb]: https://documentation-service.arm.com/static/606dc36485368c4c2b1bf62f?lang=en
[rv]: https://docs.riscv.org/reference/isa/unpriv/intro.html
[rv-imm]: https://docs.riscv.org/reference/isa/unpriv/rv32.html
[intel]: https://cdrdv2-public.intel.com/843847/253666-sdm-vol-2a-dec-24.pdf#page=31
[wasm]: https://webassembly.github.io/spec/core/binary/instructions.html
[leb]: https://webassembly.github.io/spec/core/binary/values.html#integers
[erlang]: https://www.erlang.org/doc/system/bit_syntax.html
[rust]: https://doc.rust-lang.org/reference/patterns.html#slice-patterns
[rust-let]: https://doc.rust-lang.org/reference/statements.html#let-statements
[erlang-match]: https://www.erlang.org/doc/system/expressions.html#the-match-operator
[bitranges]: https://github.com/rust-lang/rfcs/pull/29/files
[gba]: https://internals.rust-lang.org/t/pre-rfc-improved-pattern-matching-non-discrete-types-bit-limited-inputs/3182
[spans]: https://github.com/rust-lang/rfcs/pull/101/files
[subslice]: https://rust-lang.github.io/rfcs/2359-subslice-pattern-syntax.html
[bitdata1]: https://github.com/rust-lang/rfcs/pull/205/files
[bitdata2]: https://github.com/rust-lang/rfcs/pull/327/files
[revive]: https://internals.rust-lang.org/t/reviving-the-bit-data-discussion/4177/21
[binary]: https://internals.rust-lang.org/t/pre-rfc-binary-patterns/8976
[bf1]: https://github.com/rust-lang/rfcs/pull/1449/files
[bf2]: https://github.com/rust-lang/rfcs/pull/3064/files
[bf3]: https://github.com/rust-lang/rfcs/pull/3113/files
[sub]: https://support.arm.com/documentation/ddi0602/2026-03/Base-Instructions/SUB--immediate---Subtract-immediate-value-
[lnsym]: https://github.com/leanprover/LNSym/blob/9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e/Arm/Decode.lean#L55-L69
[fetch]: https://github.com/nocompiler-dev/NoCompiler/blob/b62bc18151841249963face0a38f03bd5219fb4c/lean/NoCompiler/Deployment/ELF/RV64/Basic.lean#L264-L280
[decode]: https://github.com/nocompiler-dev/NoCompiler/blob/b62bc18151841249963face0a38f03bd5219fb4c/lean/isa/rv64/NoCompiler/ISA/RV64/Isa.lean#L71-L136
[assembly]: https://github.com/nocompiler-dev/NoCompiler/blob/b62bc18151841249963face0a38f03bd5219fb4c/crates/nocompiler-cli/src/skeleton/verify.rs#L1-L10
[binsec]: https://binsec.github.io/assets/publications/papers/2015-tacas.pdf
