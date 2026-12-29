# Test the Rust macro

Run `cargo test --locked` here to compare the generated shift evaluator
with the Rust VM and exercise the attributed functions. The raw-byte
comparisons need the Shikaku compiler. Follow the [Lean checks](../../lean/superoptimize/#change-the-rule)
to generate the shift program and instruction probes. The Rust VM
must agree with Lean on each function and each single-bit change.

- [Shikaku predicates](../../superoptimize/) define what the checker asks.
- [Lean proofs](../../lean/superoptimize/) explain what a successful check establishes.
- [Compiler probes](probes/) measure the code for each target.
- [BINSEC checks](binsec/) compare control flow and memory accesses on x86-64 and AArch64.
