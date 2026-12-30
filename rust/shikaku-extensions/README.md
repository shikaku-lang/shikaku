# shikaku-extensions

Can we evaluate a graph in three temporary slots? Computing both pairs
of inputs first needs four. Finish one pair before starting the next,
and the answer changes. A compiler can supply the order as a witness.
A caller can check it at compile time.

```rust
use shikaku_extensions::graph::peak_live;

// a, b, c, d are sources. p uses a and b, q uses c and d,
// r uses p and q, and s uses p again as well as r.
const INPUTS: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
const ORDER: [usize; 8] = [3, 2, 5, 1, 0, 4, 6, 7];
const _: () = assert!(matches!(peak_live(&INPUTS, &[7], &ORDER), Some(3)));
```

This experimental `no_std` crate has no default features. Select
`graph` to use the allocation-free checker above. It counts distinct
results still needed immediately after each step, including outputs
retained by the caller. A result can reuse an input's last slot.
An invalid schedule returns `None`. An unused result needs zero slots.

Enable `sat` to add an offline builder backed by `shikaku-sat` and
`alloc`. The builder accepts up to eight nodes. It checks proposed
orders against the graph and returns a proof log for a refutation.
Check that log independently. A decision limit counts guesses only.
Exhaustion leaves the question open.

From the repository's `rust/` directory, run the experiment with

```sh
cargo run --locked -p shikaku-extensions --features sat --example schedule
```

The [experiment guide](https://github.com/shikaku-lang/shikaku/blob/main/docs/EXTENSIONS.md)
explains the clauses, the independent Lean proof of optimality, and how
to reproduce the LRAT check. This crate adds no dependencies to the
interpreter and defines no VM instructions.

Licensed under either [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT)
at your option.
