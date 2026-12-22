# Shikaku for Rust

[![crates.io](https://img.shields.io/crates/v/shikaku.svg)](https://crates.io/crates/shikaku)
[![docs.rs](https://docs.rs/shikaku/badge.svg)](https://docs.rs/shikaku/)
[![MSRV](https://img.shields.io/crates/msrv/shikaku.svg)](https://crates.io/crates/shikaku)
[![License](https://img.shields.io/crates/l/shikaku.svg)](#license)

A `no_std` interpreter for Shikaku v0.1 authorization predicates. It
borrows the caller's SHK v1 bytecode and input tables, uses a fixed stack,
and has no dependencies. Rust 1.85 or later is sufficient. Building and
testing this crate does not require Lean.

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
    // (within word:0 word:1 word:2)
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

## Compiling policies

The Lean compiler, wire specification, and proof audit guide live in the
[language repository](https://github.com/shikaku-lang/shikaku). From its
`rust/` directory, run the example below after compiling the source
`examples/grant.shk` to `grant.shkc` in the repository root:

```sh
cargo run --example eval -- ../grant.shkc --words 10,30,39 --budget 4
```

The Rust implementation is tested against shared vectors, not formally proved
equivalent to the Lean interpreter.

## License

Shikaku is licensed under the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0)
or the [MIT License](https://opensource.org/license/mit), at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in the work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms
or conditions.
