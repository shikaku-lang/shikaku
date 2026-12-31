# shikaku-extensions

This experimental `no_std` crate checks how much temporary storage a
proposed evaluation order needs. It can also search for an order
that fits a given limit. The crate has no default features.

## What does the checker count?

Enable `graph` for the allocation-free checker. A graph describes
which inputs each operation needs. Each node produces one value.
A value stays *live* while another node or the caller still needs
it. A result can reuse an input's slot at its last use.
`peak_live` checks the order and returns the largest number of live
values just after any step. An invalid order gives `None`.

## Check an order at compile time

Number the nodes `a` through `d`, then `p` through `s`, starting at
zero. The caller wants just `s`, node 7. Loading all four inputs
first would need four slots. In `ORDER`, we load `d` and `c`, then
combine them into `q` before loading `b` and `a`. Can we finish in
three slots?

```rust
use shikaku_extensions::graph::peak_live;

// a, b, c, d are sources. p uses a and b, q uses c and d,
// r uses p and q, and s uses p again as well as r.
const INPUTS: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
const ORDER: [usize; 8] = [3, 2, 5, 1, 0, 4, 6, 7];
const _: () = assert!(matches!(peak_live(&INPUTS, &[7], &ORDER), Some(3)));
```

Yes. Only `q`, `b`, and `a` are live after the fifth step. Computing
`p` releases both `b` and `a`. Keep `p` alongside `r` until the last
step because `s` needs both. An unused result needs zero slots.

## Find an order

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
