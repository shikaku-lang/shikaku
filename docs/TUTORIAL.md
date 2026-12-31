# Can I still send this reply?

Shikaku lets you write an authorization policy as a yes/no question.
Your application, called the *host*, supplies the facts, asks the
question, and decides what to do with the answer.

## When does a service need to ask again?

A *grant* lets a particular reader ask for a job's status. It can
expire or be revoked. A server can save a reply and still need
fresh facts before sending it again.

Suppose the server accepts a request. It prepares a reply, but
the first packet gets lost. Before the reader retries, the server learns
that the grant has been revoked. Should it resend the packet?

In the [ShellGuard policy](../examples/status.shk), the answer is **no**.
Let's find the line responsible, then see how the same policy answers a
harder question. What if the grant expires exactly as the retry arrives?

## Read a predicate like a Rust function

A *predicate* asks a yes/no question about its arguments. Read
`require` as "this must be true." Near the middle of
[status.shk](../examples/status.shk), `live` checks two facts. Is this
still the original authenticated exchange? Has the grant been revoked?

```text
predicate live(facts: Facts) {
    require facts.bound;
    require !facts.revoked;
}
```

On the retry, the host still recognizes the exchange, so `bound` is
true. But `revoked` is now true too. The `!` flips it to false and
the second requirement fails. In Rust you could write the same test
with two booleans.

```rust
fn live(bound: bool, revoked: bool) -> bool {
    bound && !revoked
}
```

| `bound` | `revoked` | `live` | Reason |
| --- | --- | --- | --- |
| false | false | false | The binding is missing. |
| false | true | false | Both requirements fail. |
| true | false | true | Both hold. |
| true | true | false | Revocation wins even on a bound exchange. |

Read up one level in [the policy](../examples/status.shk).

```text
predicate eligible(grant: Grant, facts: Facts) {
    require live(facts);
    require grant.reader != grant.owner;
}
```

`eligible` adds a condition specific to this restricted reader. The owner
has a separate path. Now read the top-level decision.

```text
predicate status(grant: Grant, request: Request, facts: Facts) {
    require eligible(grant, facts);
    require matches(grant, request, facts);
    require valid(grant, request, facts);
}
```

Requiring all three is called a *conjunction*. With the inputs fixed,
there is one answer. The host already chose a reader, so the only
question is whether that reader qualifies. Rust's `&&` can
skip its right side. The VM evaluates both, so even a revoked request
needs a complete set of inputs.

**Try predicting a retry.** At admission the exchange is bound, the
reader differs from the owner, and every other check passes. At delivery
only `revoked` changes to `true`. Follow the failed condition back up
through `live`, `eligible`, and `status`. The [Rust host](../rust/examples/status.rs)
computes whether it could release the cached reply. The example never
touches a socket.

## Find the value behind a name

Open [`matches` and the `entry` block](../examples/status.shk) side by side.

```text
predicate matches(g: Grant, q: Request, t: Facts) {
    require q.subject == g.reader;
    require q.job == g.job;
    require t.window == g.window;
}
```

The call `matches(grant, request, facts)` gives the local names `g`,
`q`, and `t` their meanings, in that order. Follow the second requirement.

| In the predicate | At the call | In `entry status` | In Rust |
| --- | --- | --- | --- |
| `q.job` | `request.job` | `id:0` | `ids[0]` |
| `g.job` | `grant.job` | `id:1` | `ids[1]` |

The compiler expands the call and emits two loads and an equality test.
You can recognize `(eq.id id:0 id:1)` in the hand-written
[core version](../examples/status.core.shk). Both spellings compile to
the same bytes. An `entry` assigns slots. It leaves the work of filling
them to the application.

**Try a mistake.** With [Elan](https://lean-lang.org/install/) installed,
run these commands from the repository root. This copy **intentionally
fails to compile**. The original file stays intact.

```sh
(
  cd lean
  lake build
  sed 's/q.job == g.job/q.job == g.window/' ../examples/status.shk > .lake/wrong.shk
  lake env lean --run Main.lean compile .lake/wrong.shk .lake/wrong.shkc
)
```

Look for `cannot compare JobId and WindowId`. The two types have different
names even though each contains 16 bytes, just as two Rust newtypes can
wrap `[u8; 16]`. This is *nominal typing*. Once both become VM identifiers,
the VM cannot detect a host that fills a job slot with a window. See
[the type checker](TYPES.md#how-the-frontend-checks-a-predicate) and
`lowerTest` in [Surface.lean](../lean/Shikaku/Surface.lean).

## Put a clock on it

The last predicate in [status.shk](../examples/status.shk) uses two clocks.

```text
predicate valid(grant: Grant, request: Request, facts: Facts) {
    // The certificate uses Unix seconds. The grant uses monotonic ticks.
    require request.valid_from <= facts.unix < request.valid_until;
    require within(grant.claimed, grant.lifetime, facts.elapsed);
}
```

The first test compares a time with two endpoints. The second gives a
start and a duration. A grant made at tick 10 for 30 ticks covers
`10, 11, ..., 39`. This is the half-open interval `[10, 40)`. Including
40 would give the reader 31 ticks. A lifetime of zero covers none.

To isolate that second test, use [grant.shk](../examples/grant.shk).
It uses the core spelling, with the operation first and its three
arguments following it.

```text
(within word:0 word:1 word:2)
```

The smaller program numbers its own words from zero. In the larger
policy, the same three inputs live at `word:6` through `word:8`.
Run this from the repository root with Elan and [Rust](https://rustup.rs/).
For a Rust-only start, use the [same bytes directly](../rust/README.md#quick-start).

```sh
(
  cd lean
  lake build
  lake env lean --run Main.lean compile ../examples/grant.shk ../grant.shkc
  lake env lean --run Main.lean inspect ../grant.shkc
)
cargo run -q --manifest-path rust/Cargo.toml --example eval -- grant.shkc --words 10,30,39 --budget 4
```

```text
12 bytes, 4 instructions
0  0 -> 1  word:0
1  1 -> 2  word:1
2  2 -> 3  word:2
3  3 -> 1  within
allow
```

`inspect` shows the instruction number and the stack depth before and
after it. Only `eval` knows the values. Imagine writing each new value
at the right edge of a list.

| After instruction | Stack at tick 39 | Stack at tick 40 |
| --- | --- | --- |
| `word:0` | `[10]` | `[10]` |
| `word:1` | `[10, 30]` | `[10, 30]` |
| `word:2` | `[10, 30, 39]` | `[10, 30, 40]` |
| `within` | `[true]` | `[false]` |

The last instruction takes three numbers off the stack and puts back
one Boolean. Its depth drops by two. The [Rust implementation](../rust/src/lib.rs)
pops the current time first and compares the grant's age with its lifetime.
[Reading Lean](LEAN.md#why-subtract) explains why that works even if
adding the lifetime would overflow.

Try the last command again with each pair of options. The [example
driver](../rust/examples/eval.rs) gives distinct exit codes so a script
can tell an expired grant from a broken invocation.

| `--words` | `--budget` | Output | Exit |
| --- | --- | --- | --- |
| `10,30,40` | `4` | `deny` | 1 |
| `10,30` | `4` | `eval: missing input` | 2 |
| `10,30` | `3` | `eval: insufficient instruction budget` | 2 |

Why does the last error change? The VM already knows it needs four
instructions, so it can reject a budget of three before reading a slot.

## Who decides what to believe?

The host supplies `bound`. Why not let a credential simply assert
that its holder may read the job? Think about who made the assertion,
then ask who gave them authority over this particular job.

That question runs through [Abadi and colleagues' access-control
calculus](https://research.google/pubs/a-calculus-for-access-control-in-distributed-systems-2/).
In 2002 John DeTreville's [Binder](INFLUENCES.md#credentials-as-policy)
let a signed certificate carry logic rules. Importing a rule preserved
who said it. A service could then decide which conclusions to draw.
In Shikaku v0.2 the host settles those questions before supplying facts.
There is no certificate reader hiding behind `require`.

Now [run the full policy three ways](THREE-WAYS.md). Find out which
parts you can put in a production binary, which you can keep in tests,
and how to check that the two answers agree.
