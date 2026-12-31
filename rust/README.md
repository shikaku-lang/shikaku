# Shikaku for Rust

[![crates.io](https://img.shields.io/crates/v/shikaku.svg)](https://crates.io/crates/shikaku)
[![docs.rs](https://docs.rs/shikaku/badge.svg)](https://docs.rs/shikaku/)
[![MSRV](https://img.shields.io/crates/msrv/shikaku.svg)](https://crates.io/crates/shikaku)
[![License](https://img.shields.io/crates/l/shikaku.svg)](#license)

A `no_std` interpreter for Shikaku v0.2 authorization predicates. It
borrows the caller's bytecode and input tables, uses a fixed stack,
and has no dependencies by default. Rust 1.85 or later is sufficient. Building and
testing this crate does not require Lean. See the
[changelog](https://github.com/shikaku-lang/shikaku/blob/main/rust/CHANGELOG.md)
for release notes.

Shikaku v0.2 is in development. The `0.2.0-pre` interpreter implements
the current [opcode table](https://github.com/shikaku-lang/shikaku/blob/main/docs/GRAMMAR.md#bytecode).
Opcode assignments and encodings may still change during development.

Use this crate when your application needs to load a reviewed policy as
data. For a fixed rule you can also [generate a standalone Rust function](https://github.com/shikaku-lang/shikaku/blob/main/docs/THREE-WAYS.md#generate-a-rust-function).
To check an existing implementation, [use Shikaku in a Kani harness](https://github.com/shikaku-lang/shikaku/blob/main/docs/THREE-WAYS.md#model-check-rust).

## Quick start

```sh
cargo add shikaku
```

Validate the bytecode once, then evaluate it against fresh facts. This
12-byte program checks a grant starting at tick 10 with a lifetime of
30 ticks. The last valid tick is 39.

```rust
use shikaku::{Error, Facts, Program};

fn main() -> Result<(), Error> {
    // Word slots: grant start, lifetime, and current tick.
    let bytes = [b'S', b'H', b'K', 1, 2, 0, 2, 1, 2, 2, 12, 0];
    let grant = Program::validate(&bytes)?;
    assert_eq!(grant.instruction_count(), 4);
    assert_eq!(grant.requirements().words, 3);

    for (now, expected) in [(39, true), (40, false)] {
        let facts = Facts {
            words: &[10, 30, now],
            ..Facts::default()
        };
        assert_eq!(grant.evaluate(facts, 4)?, expected);
    }
    Ok(())
}
```

Validation checks that a program is structurally executable. Anyone can
write a valid predicate that returns `true`. The host must choose a trusted
policy, bind fresh facts to the expected slots, and grant access only on
`Ok(true)`. Errors and denials are distinct.

The budget counts instructions. For this program, a budget below four returns
[`Error::BudgetExceeded`](https://docs.rs/shikaku/latest/shikaku/enum.Error.html#variant.BudgetExceeded)
before the interpreter reads any facts.

Shikaku v0.2 also runs existing v0.1 bytecode. Upgrade the interpreter
before deploying sums (opcode 13), wide literals (14), or bit tests (15).
The VM compares `a + b` with `c` exactly, even when the sum exceeds
`u64::MAX`. Literal values from 256 through `u64::MAX` occupy ten bytes
but still cost one instruction. Use `Program::instruction_count()` for
the budget and `MAX_PROGRAM_BYTES` for a buffer size.

The [first tutorial](https://github.com/shikaku-lang/shikaku/blob/main/docs/TUTORIAL.md#put-a-clock-on-it)
shows the contents of the stack after each instruction. The [Lean walkthrough](https://github.com/shikaku-lang/shikaku/blob/main/docs/LEAN.md#why-subtract)
explains why the VM can check the grant's age even if its expiration
would overflow. See [`Program::evaluate`](https://docs.rs/shikaku/latest/shikaku/struct.Program.html#method.evaluate)
for the distinction between missing inputs and a denial.

## Borrowed byte inputs

The [fingerprint policy](https://github.com/shikaku-lang/shikaku/blob/main/examples/fingerprint.shk)
uses a 32-byte public fingerprint and a candidate of at most 64 bytes.
In this checkout, validate its marker `02` file with
`shikaku::bytes::Program::validate`. Supply both views from one
snapshot and set limits of three instructions and 32 byte pairs.

```rust
use shikaku::{Facts, bytes};

fn matches(
    program: &bytes::Program<'_>,
    expected: &[u8; 32],
    candidate: &[u8],
) -> Result<bool, bytes::Error> {
    program.evaluate(Facts::default(), &[expected, candidate], 3, 32)
}
```

A 33-byte candidate returns `Ok(false)`. A 65-byte candidate returns
`Err(bytes::Error::LengthMismatch)` before any comparison. Equality can
stop early, so use public data. The [module example](https://github.com/shikaku-lang/shikaku/blob/main/rust/src/bytes.rs)
includes the complete bytecode and runs without Lean.

Use `bytes::MAX_PROGRAM_BYTES` for a marker `02` program buffer.
The original `Program`, the `eval` example, and the C interface accept
only marker `01`. Their calling conventions are unchanged.

## Destructuring binary data

The [frame policy](https://github.com/shikaku-lang/shikaku/blob/main/examples/frame.shk)
reads an eight-bit count that starts halfway through a byte. Does it
match the number of bytes between the header and trailer? Validate
the marker `03` program with `shikaku::patterns::Program::validate`,
then supply the complete frame as a single borrowed input.

```rust
use shikaku::{Facts, patterns};

fn fits(program: &patterns::Program<'_>, wire: &[u8]) -> Result<bool, patterns::Error> {
    program.evaluate(Facts::default(), &[wire], 15, 0, 6)
}
```

In hex, `01 20 24 00 91 FF` carries two bytes and returns `Ok(true)`.
Changing `24` to `04` says there are zero bytes and returns `Ok(false)`.
With only `01 20 FF`, the header is incomplete. Recognition stops with
`Err(patterns::Error::RecognitionFailed)` before the comparison.

Two splits, five fields, and eight body instructions cost 15 steps.
No whole views are compared, so the pair budget is zero. The two
markers, tag, and kind each cost one byte read. The count touches two
bytes, bringing the read budget to six. Check `instruction_count()`
and `requirements()` for each policy. The VM stores up to 32 local
words and 32 local views without allocating. Use
`patterns::MAX_PROGRAM_BYTES` for a marker `03` program buffer.

## Does my Rust function agree with a specification?

A MIDI Note On message with velocity zero releases a key. A receiver
that inspects only the status byte can start a note instead. Enable
the `verify` feature to test a Rust function on every recognized input.

```rust
#[test]
fn verify_starts_note() {
    shikaku::assert_agrees!("examples/midi.shk", starts_note);
}
```

Paths are relative to the caller's `Cargo.toml`. The macro reads the
source and the matching `.shk.agreement` file produced by Lean. The
[MIDI walkthrough](https://github.com/shikaku-lang/shikaku/blob/main/docs/BINARY.md#does-this-message-start-a-note)
shows how to generate both the test inputs and the field names in a
failure report. The macro runs at build time. The test calls your
function at run time. The interpreter still works without `std` or
an allocator.

## Calling from C

Enable `ffi` for the allocation-free C interface. Add `std` for a
standalone host library. See the [C guide](https://github.com/shikaku-lang/shikaku/blob/main/rust/FFI.md)
and [generated header](https://github.com/shikaku-lang/shikaku/blob/main/rust/include/shikaku.h).
Only the FFI module permits unsafe code, and only with `ffi` enabled.

## Compiling policies

The Lean compiler, wire specification, and proof audit guide live in the
[language repository](https://github.com/shikaku-lang/shikaku). From its
`rust/` directory, run the example below after compiling the source
`examples/grant.shk` to `grant.shkc` in the repository root:

```sh
cargo run --example eval -- ../grant.shkc --words 10,30,39 --budget 4
```

The [status example](https://github.com/shikaku-lang/shikaku/blob/main/rust/examples/status.rs)
uses [generated Rust bindings](https://github.com/shikaku-lang/shikaku/blob/main/docs/THREE-WAYS.md#generate-typed-rust-bindings)
to keep Unix seconds and monotonic ticks distinct. It accepts only the
program that came with those bindings. Use `eval` for other scalar programs.
The [audit guide](https://github.com/shikaku-lang/shikaku/blob/main/docs/AUDIT.md#check-the-generated-rust)
explains the shared test cases and fixed-program Kani comparison. General
equivalence of the Rust and Lean interpreters remains open.

## License

Shikaku is licensed under the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0)
or the [MIT License](https://opensource.org/license/mit), at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in the work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms
or conditions.
