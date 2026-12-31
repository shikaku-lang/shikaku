# Destructuring binary data

*In memory of Joe Armstrong.*

To *destructure* a byte string is to describe its layout and give names
to the parts a policy needs. A Shikaku pattern can check fixed bits,
read an unsigned integer, and borrow a range of bytes from the same
input. The policy can then ask questions about those parts by name.

## Where does one field end and the next begin?

[Erlang's bit syntax](https://www.erlang.org/doc/system/bit_syntax.html)
lets you describe the layout of a packet in the same expression that
takes it apart. Shikaku uses the same idea at two scales. A *slice
pattern* separates whole bytes. A *bit pattern* gives each integer
field a width in bits, so a field can start halfway through one byte
and end halfway through the next.

We can use both patterns on a single frame. First strip off its outer
markers. Then read the count in its header. If we locate the payload
independently of that count, we can check the sender's arithmetic.

## Where does the payload end?

The host supplies [one frame](../examples/frame.shk) in `f.wire`.
It must start with `01` and end with `FF`. In hex, our sample is
`01 20 24 00 91 FF`. How can we check that the sender counted the
data bytes correctly?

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

## Which register does the instruction write?

Keep the same outer markers, but put an instruction between them.
In the [AArch64 example](../examples/framed-add.shk), the first byte
of `20 04 00 91` holds parts of two register numbers. The bit pattern
gives the high three bits to the source and the low five to the
destination, `rd`. The low five bits of `20` are zero, so the
instruction writes X0. Change that byte to `24` and the destination
is X4. The instruction still matches the format, but `rd == 0` fails.

## Does this message start a note?

In [MIDI 1.0](https://midi.org/summary-of-midi-1-0-messages), the
three bytes `90 3C 40` tell a synthesizer to play middle C. The last
byte is the velocity, a measure of how hard the player struck the key.
Change it to zero and the sender is [releasing the key](https://midi.org/community/midi-software/note-off-two-different-ways).
A receiver that looks only at the first byte could start another note.

Can we check every such message against a Rust decoder? Here is the
decision in [midi.shk](../examples/midi.shk).

```rust
predicate starts_note(message: [u8; 3]) {
    let bits [
        9: uint<4>, channel: uint<4>,
        0: uint<1>, note: uint<7>,
        0: uint<1>, velocity: uint<7>,
    ] = message;

    require velocity != 0;
}
```

The pattern answers **which messages should we try?** The literals
fix six bits. The channel, note, and velocity have 4 + 7 + 7 free
bits, giving 16 x 128 x 128 = 262,144 messages. The `require` clause
answers **what should the receiver do?** Filtering out velocity zero
before calling Rust would hide the very bug we want to catch.

Give the [existing receiver](../rust/examples/midi/main.rs) and the
specification the same three bytes. The test needs only the path to
the specification and the Rust function to call.

```rust
#[test]
fn verify_starts_note() {
    shikaku::assert_agrees!("examples/midi.shk", starts_note);
}
```

Enable Shikaku's `verify` feature in the test crate. Paths are relative
to its `Cargo.toml`. A closure can adapt an existing decoder to
`Fn([u8; 3]) -> bool`. Feed it the original bytes and report whether
the decoder emitted a note start. It must terminate and give the same
answer each time. A dropped release and a delivered release both give
`false`. Checking delivery requires observing the release too.

From the repository root, run the test and try the receiver that
ignores velocity. The second command deliberately exits with status 1.

```sh
cargo test --locked --release --manifest-path rust/Cargo.toml --features verify --example midi
cargo run -q --locked --release --manifest-path rust/Cargo.toml --features verify --example midi -- --broken
```

```text
error: implementation disagrees with specification

    message  = [0x90, 0x00, 0x00]
    channel  = 0
    note     = 0
    velocity = 0

    expected: false
    observed: true

2048 of 262144 inputs disagree
```

Every key on every channel exposes the bug. The checker reports the
first disagreement in byte order. Try a receiver that misbehaves only
on middle C. The test reports `90 3C 00` and one disagreement.

### Where do the inputs and names come from?

Bytecode stores local slots and discards names. Even the note number,
which the decision never reads, matters to the musician. The
[compiler](../lean/Shikaku/Agreement.lean) saves each name with the
slot it assigned, the program, and the exact source in one
[agreement file](../examples/midi.shk.agreement). Regenerate it after
editing the source. The checked-in file lets Rust users run the example
without Lean.

```sh
cd lean
lake build
lake env lean --run Main.lean agreement ../examples/midi.shk ../examples/midi.shk.agreement
```

The [macro](../rust/shikaku-derive/src/lib.rs) tracks both files and
rejects stale source. Treat the generated file like generated Rust.
Comparing the source detects stale output, but someone could edit the
bytecode and leave the source intact. CI regenerates the file and
compares it byte for byte. It also passes a separately compiled
`.shkc` to the example to check the program used for the test.

The [checker](../rust/src/patterns/agreement.rs) accepts one exact
byte array in `bytes:0` and one complete pattern of integer fields.
It checks the contract and capture slots against the validated program.
For each case number, it places the digits of that number in the free
bit positions, including any `_` fields that Rust could inspect.
Reading those bits back recovers the case number. Each recognized
message therefore appears exactly once. The VM decides each message
and decodes the first counterexample for display. An evaluation error
fails the check.

Different status tags and high bits in the two data bytes fail
recognition and are outside this comparison. Moving all the literals
into `require` would leave 24 free bits. The checker rejects tests
above 20 free bits (1,048,576 calls) before invoking Rust. It never
silently samples a larger domain. For a fallible check, use
`shikaku::agreement!("examples/midi.shk").check(starts_note)`.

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

The [AArch64 negation pattern](../superoptimize/aarch64/negate.shk)
consumes a whole function, including the return. Change the arithmetic
shift from 31 to 30. The instruction still decodes, but now a second
bit contributes to the mask. The pattern rejects that operand.
[Lean](../lean/superoptimize/aarch64/Negate.lean) separately checks the
return value for the original 16 bytes.

The [pi32v2 policy](../superoptimize/pi32v2/asr-bytes.shk) consumes both inputs
exactly. It recognizes two shifts and checks the registers and encoded
counts of a proposed replacement. For a shift by 31 followed by a shift
by one, the final word alone can obscure a difference in carry. See
[the counterexample](../rfcs/0004-binary-patterns.md#when-does-a-shorter-sequence-change-a-flag).

These checks establish the conditions of a particular rule. A compiler
also needs to prove the rule preserves the observable machine state and
that it applies at the chosen site. The [offline search example](WITNESSES.md#can-we-discover-optimizations-offline)
shows how to prove a reusable rule for Shikaku's own VM. The
[proof audit](AUDIT.md#check-binary-patterns) describes the separate
guarantees for extracting fields and running a validated pattern.
