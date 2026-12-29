# Destructuring binary data

*In memory of Joe Armstrong.*

[Erlang's bit syntax](https://www.erlang.org/doc/system/bit_syntax.html)
lets you describe the layout of a packet in the same expression that
takes it apart. Try that idea on a machine instruction. Which register
does `20 04 00 91` write?

In the [AArch64 example](../examples/framed-add.shk), the first byte
holds parts of two register numbers. The low five bits of `20` are
zero, so the instruction writes X0. Change that byte to `24` and the
destination is X4. Both instructions have the same size. To tell them
apart we need to look inside a byte.

## Where does the payload end?

Start with a simpler [frame](../examples/frame.shk). In hex,
`01 20 24 00 91 FF` represents a record with two bytes of data.
How can we check that the sender counted those bytes correctly?

```rust
    let [1, record @ .., 255] = f.wire;
```

The [slice pattern](https://doc.rust-lang.org/reference/patterns.html#slice-patterns)
checks the first and last bytes. Between them, `record` borrows
`20 24 00 91`. An `FF` inside the record is ordinary data. Only its
position makes the last byte a trailer.

```rust
    let bits [2: uint<4>, count: u8, kind: uint<4>, body @ ..] = record;
```

Read each byte from its most significant bit. A hex digit gives us
exactly four bits, so we can read the two header bytes one digit at
a time.

| Digits in `20 24` | Field | Meaning |
| --- | --- | --- |
| `2` | `2: uint<4>` | The format requires this tag. |
| `0 2` | `count: u8` | The low half of the first byte and high half of the second encode 2. |
| `4` | `kind: uint<4>` | The low half of the second byte encodes 4. |

The header consumed 4 + 8 + 4 = 16 bits. This leaves `00 91` for
`body`. The sender can put any value in `count` without changing
the extent of that view. Now we can compare two independent facts.

```rust
    require kind == 4;
    require count == len(body);
```

The [entry](../examples/frame.shk) assigns just `f.wire = bytes:0;`.
At most 259 bytes enter the policy. Removing the two markers leaves
at most 257 for `record`. Removing the two header bytes gives `body`
the type `[u8; 0..=255]`. The [type checker](TYPES.md#binary-patterns)
computes those bounds before seeing any data.

## What happens on a mismatch?

| Frame in hex | Result | Why |
| --- | --- | --- |
| `01 20 24 00 91 FF` | True | Two bytes remain. |
| `01 20 04 00 91 FF` | False | The sender claimed zero. |
| `01 20 04 FF` | True | No bytes remain. |
| `01 30 24 00 91 FF` | Recognition error | The format tag is 3. |
| `01 20 FF` | Recognition error | The record ends halfway through the header. |

**Only a Boolean decision can be negated.** If the last row were
allowed to borrow the trailer, it would interpret the first half of
`FF` as part of the count. Instead, the second pattern sees just
`20` and fails. Calling the predicate under `!`, in a disjunction,
or in an inactive match arm still requires a complete header.

Use a literal in a pattern for a format requirement. To ask a Boolean
question about a tag, bind it to a name and compare it in a `require`.
Either choice still requires enough bytes for the field.

## Run the examples

From `lean/` in a [built checkout](LEAN.md#ask-lean), compare the
[named](../examples/frame.shk) and [core](../examples/frame.core.shk)
programs, write the three example files, and inspect the frame.

```sh
lake env lean -DwarningAsError=true --run CheckPatterns.lean
lake env lean --run Main.lean inspect ../frame.shkc
```

From `rust/`, compare both frame files with hand-written bytecode
and check the pi32v2 example across all 32 x 32 x 32 shift counts.

```sh
SHIKAKU_FRAME_FILE=../frame.shkc SHIKAKU_FRAMED_ADD_FILE=../framed-add.shkc cargo test --locked --test binary_patterns -- --include-ignored
```

| Example | File bytes | Steps | Field byte reads | Peak stack | Local words | Local views |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Count a payload](../examples/frame.shk) | 84 | 15 | 6 | 3 | 2 | 2 |
| [Recognize ADD](../examples/framed-add.shk) | 136 | 35 | 10 | 7 | 6 | 2 |
| [Check an ASR rewrite](../superoptimize/pi32v2/asr-bytes.shk) | 286 | 82 | 18 | 13 | 9 | 1 |

The count example takes two split steps, five fixed fields, and eight
decision instructions. Each marker, the tag, and the kind cost one
byte read. The count touches two bytes, bringing the total to six.
Overlapping fields can charge for the same byte twice. None of these
examples compares whole views, so all three reserve zero byte pairs.

For a Rust host, [validate the file once](../rust/README.md#destructuring-binary-data).
Check the requirements against the host's own limits. For each call,
supply one stable snapshot, the step allowance, the byte pair allowance,
and the field read allowance, in that order. Short budgets, missing
inputs, and invalid host lengths fail before recognition. Act only on
`Ok(true)`. Preserve the checked bytes until the action completes.
The [budgets](GRAMMAR.md#validation-and-budget) bound work. Lengths,
literal comparisons, and mismatches can affect timing. Use public inputs.

## Which bytes did we check?

The [ADD policy](../examples/framed-add.shk) allows another instruction
after the first. It makes no claim about those remaining bytes. For a
policy about one complete instruction, remove `next @ ..` to require
exact consumption. The host still chooses the input range and the
instruction set.

The [pi32v2 policy](../superoptimize/pi32v2/asr-bytes.shk) consumes both inputs
exactly. It recognizes two shifts and checks the registers and encoded
counts of a proposed replacement. For a shift by 31 followed by a shift
by one, the final word alone can obscure a difference in carry. See
[the counterexample](../rfcs/0004-binary-patterns.md#when-does-a-shorter-sequence-change-a-flag).

The [AArch64 negation pattern](../superoptimize/aarch64/negate.shk)
consumes a whole function, including the return. Change the arithmetic
shift from 31 to 30. The instruction still decodes, but now a second
bit contributes to the mask. The pattern rejects that operand.
[Lean](../lean/superoptimize/aarch64/Negate.lean) separately checks the
return value for the original 16 bytes.

These checks establish the conditions of a particular rule. A compiler
also needs to prove the rule preserves the observable machine state and
that it applies at the chosen site. The [offline search example](WITNESSES.md#can-we-discover-optimizations-offline)
shows how to prove a reusable rule for Shikaku's own VM. The
[proof audit](AUDIT.md#check-binary-patterns) describes the separate
guarantees for extracting fields and running a validated pattern.
