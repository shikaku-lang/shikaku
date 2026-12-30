# Test the Rust macro

Run `cargo test --locked` here to compare the generated Rust predicates
with the VM and exercise the attributed functions. [The comparison](vm.rs)
reads `policy.rs` and `checker.rs` directly from the core crate, with
[cost](policy_program.rs) and [shift](checker_program.rs) bytecode here
as test fixtures. It builds the VM tables independently from the named
Rust records so a change in field order cannot silently change both.

The raw-byte comparisons need the Shikaku compiler. Follow the
[Lean checks](../../lean/superoptimize/#change-the-rule)
to generate the shift program and instruction probes. The Rust VM
must agree with Lean on each function and each single-bit change.

The caller renames its dependency to `optimizer`. Each emitted
certificate has to find the checker through that name. The
[library test](../../rust/superoptimize/tests/search.rs) also compiles
the same search with and without the `derive` feature.

- [Shikaku predicates](../../superoptimize/) define what the checker asks.
- [Lean proofs](../../lean/superoptimize/) explain what a successful check establishes.
- [Compiler probes](probes/) measure the code for each target.
- [Force every recipe](probes/#does-the-attribute-emit-the-recipe-we-measured) through the public attribute with temporary costs.
- [BINSEC checks](binsec/) compare control flow and memory accesses on x86-64 and AArch64.
