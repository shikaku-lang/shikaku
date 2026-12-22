# Shikaku for Rust

A `no_std` interpreter for Shikaku v1 authorization predicates. It borrows
the caller's bytecode and input tables, uses a fixed stack, and has no
dependencies. Rust 1.85 or later is sufficient. Building and testing this
crate does not require Lean.

```rust
use shikaku::{Error, Facts, Program};

fn main() -> Result<(), Error> {
    // (within word:0 word:1 word:2)
    let bytes = [b'S', b'H', b'K', 1, 2, 0, 2, 1, 2, 2, 12, 0];
    let grant = Program::validate(&bytes)?;
    assert_eq!(grant.instruction_count(), 4);
    assert_eq!(grant.requirements().words, 3);

    let facts = Facts { words: &[10, 30, 39], ..Facts::default() };
    assert_eq!(grant.evaluate(facts, 4), Ok(true));
    Ok(())
}
```

Validation checks that a program is structurally executable. Anyone can
write a valid predicate that returns `true`. The host must choose a trusted
policy, bind fresh facts to the expected slots, and grant access only on
`Ok(true)`. Errors and denials are distinct.

For a policy compiled in the parent directory, run from this directory:

```sh
cargo run --example eval -- ../grant.shk --words 10,30,39 --budget 4
```

The [language repository](https://github.com/shikaku-lang/shikaku)
contains the Lean compiler, wire specification, and proof audit guide.
The Rust implementation is tested against shared vectors, not formally proved
equivalent to the Lean interpreter.

Licensed under Apache-2.0 or MIT, at your option.
