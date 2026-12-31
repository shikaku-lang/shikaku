# superoptimize-core

Search for a cheaper integer expression and check its compilation certificate without a procedural macro. This crate uses `no_std` and needs no allocator.

**Experimental. Do not use in production, especially for cryptography.**

## Synthesize a Boolean function

For each bit position, select X when Z is clear and Y when Z is set. Number the input rows by `x + 2*y + 4*z`. The low nibble of the truth table copies X (`0xa`) and the high nibble copies Y (`0xc`).

```rust
use superoptimize_core::boolean::{synthesize, Program};

const SELECT: Program = synthesize(0xca).unwrap();
assert_eq!(SELECT.len(), 3);
assert_eq!(synthesize(0x01), None);
```

Use `Program::step` to read each update. AND, OR, and XOR can only write X and Y. Read the result from X. These gates always return zero for three zero inputs, so bit zero of the truth table must be clear. The 512-byte table supplies a shortest program for every other case. Pass a public function description to the lookup, never secret data.

## Reuse values the caller already has

Suppose we have three bitmaps and want the entries present in exactly two of them. From the original inputs this takes five updates. If another operation already computed the intersection and union of the first two bitmaps, what is the cheapest way to finish?

```rust
use superoptimize_core::boolean::{Gate, INPUTS, Input, Update, synthesize, synthesize_from};

// Each bit of these columns represents one possible membership triple.
let [x, y, z] = INPUTS;
let exactly_two = (x & y & !z) | (x & !y & z) | (!x & y & z);
let live = [x & y, x | y, z];
let suffix = synthesize_from(exactly_two, live).unwrap();

assert_eq!(synthesize(exactly_two).unwrap().len(), 5);
assert_eq!(suffix.len(), 2);
assert_eq!(suffix.step(0), Some(Update::X(Gate::Xor, Input::Z)));
assert_eq!(suffix.step(1), Some(Update::X(Gate::And, Input::Y)));
assert!(suffix.computes(exactly_two, live));
```

The two updates compute `(intersection ^ z) & union`. Outside the union we can never have two memberships. Inside, we need `z` if just one of the first two bits was set, and its complement if both were set. The count excludes producing the intersection and union. The caller must supply those values in the stated order.

If two original rows now look identical and need different answers, no sequence of updates can work. `synthesize_from` rejects that case and derives which register triples are reachable for the rest. Use `synthesize_with_care` directly only when you can justify which rows may be ignored. All three searches and `Program::computes` are available in constant expressions.

## Choose a measured implementation

For example, the RV32IMAC profile can implement saturating subtraction in 24 bytes by branching on overflow. That branch can reveal either operand. With either one secret, the smallest eligible implementation uses a 30-byte XOR correction.

```rust
use superoptimize_core::{Goal, Operation, Optimizer, Recipe, Request, Target};

const SUB: Request = Request {
    operation: Operation::Difference,
    goal: Goal::Size,
    constant_time: true,
    public_input: false,
};

let optimizer = Optimizer::new().unwrap();
let winner = optimizer.search(Target::Rv32imac, SUB).unwrap();
assert_eq!(winner, Some(Recipe::Xor));

const _: () = assert!(SUB.verify(Target::Rv32imac, Recipe::Xor));
const _: () = assert!(!SUB.verify(Target::Rv32imac, Recipe::Blend));
```

The caller chooses a target explicitly. Shikaku compiles the [cost and disclosure rule](https://github.com/shikaku-lang/shikaku/blob/main/superoptimize/policy.shk) ahead of time to [a Rust predicate](https://github.com/shikaku-lang/shikaku/blob/main/rust/superoptimize-core/src/policy.rs). The search tightens the cost bound after each success. The constant checker fixes that bound at the proposed winner's cost and checks the entire table with the same predicate. Costs count encoded bytes or static instructions. The first eligible recipe wins a tie.

An absent winner gives `Ok(None)`. Both methods retain their original `Result` types, including the published `shikaku::Error` type. The optimizer has no interpreter state and no bytecode to validate. The [comparison tests](https://github.com/shikaku-lang/shikaku/blob/main/tests/superoptimize/vm.rs) run the VM separately.

The shift predicate runs as generated Rust in both paths. All profiles check the same abstract shift witness before projecting it to a Rust word. The witness preserves carry in the reference instruction model, even on targets where the emitted Rust operation exposes only the word. A shift by 31 alone gives the correct Rust result for this pair, but the proposed machine instruction would leave bit 30 in carry. The second shift should leave bit 31 there.

```compile_fail,E0080
use superoptimize_core::{Goal, Operation, Recipe, Request, Target};

const PAIR: Request = Request {
    operation: Operation::Shift { first: 31, second: 1 },
    goal: Goal::Size,
    constant_time: false,
    public_input: false,
};
const _: () = assert!(PAIR.verify(Target::Aarch64, Recipe::Shift(31)));
```

The [superoptimize](https://crates.io/crates/superoptimize) crate re-exports this API and provides a Rust attribute. Its [proof guide](https://github.com/shikaku-lang/shikaku/tree/main/lean/superoptimize) describes the limits of the instruction and trace models. A successful check says nothing about an arbitrary linked binary or actual hardware latency.

Licensed under either the MIT or Apache License, Version 2.0, at your option.

Developed with assistance from OpenAI Codex.
