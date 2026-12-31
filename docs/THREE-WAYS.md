# One policy, three ways to use it

You can run a Shikaku policy in a Rust service or use it to check
the Rust code that already makes the decision. The choice depends
on when you want to fix the rule and where you want to check it.

## What goes into the server?

Suppose you maintain a Rust server. A reader can ask for the status of
a job owned by someone else. A retry may return the cached status only
if the reader is still entitled to it. Where should that rule live?

| Goal | Use Shikaku as | What you ship |
| --- | --- | --- |
| Load a different reviewed policy without rebuilding the host | [An embedded VM](#embed-the-vm) | The `shikaku` crate and selected bytecode |
| Bake one rule into a binary | [A Rust code generator](#generate-a-named-rust-predicate) | A compiled Rust function |
| Check an existing implementation against a rule | [A model for Kani](#model-check-rust) | Your own code. The model can stay in tests. |

These are separate choices. You can use the VM in a test harness, check
the generated function against it, and deploy only the function. Neither
Rust path needs a Lean runtime. If `predicate` or `require` is new to you,
[start with the retry](TUTORIAL.md).

## Build the common input

All three paths start with the same status policy. First compile it
to bytecode so we can see which checks each path needs to perform.

Use [Elan](https://lean-lang.org/install/) for the [pinned Lean toolchain](../lean/lean-toolchain)
and [Rust](https://rustup.rs/) 1.85 or later. Run the blocks in this
guide from the repository root. Only the last check needs Kani.

```sh
(
  cd lean
  lake build
  lake env lean --run Main.lean compile ../examples/status.shk ../status.shkc
  lake env lean --run Main.lean inspect ../status.shkc
)
```

The [driver](../lean/Main.lean) reads [the named policy](../examples/status.shk).
The [frontend](../lean/Shikaku/Frontend.lean) resolves names and types,
then the [compiler](../lean/Shikaku/Compiler.lean) arranges the tests in
execution order. The [encoder](../lean/Shikaku/Wire.lean) writes a
four-byte header and 34 short instructions of two bytes each. That accounts for all
`4 + 2 * 34 = 72` bytes. No job, clock reading, or reader is baked into them.

Look for this part of the trace.

```text
23  3 -> 4  word:4
24  4 -> 5  word:5
25  5 -> 4  lt
```

At instruction 23 the stack already holds three earlier results. The
next two loads put the current Unix time and the certificate's end on
top. `lt` takes both and leaves a single flag, `now < end`. We'll follow
that flag into each Rust path.

## Embed the VM

Use the [compiled status program](#build-the-common-input) with the example host.

```sh
cargo run -q --manifest-path rust/Cargo.toml --example status -- status.shkc
```

```text
72 bytes, 34 instructions
admission: true
delivery (still live): true
delivery (revoked): false
delivery (lease expired): false
delivery (certificate expired): false
```

Open [the host](../rust/examples/status.rs) at `snapshot`. Each row
below changes the inputs of a **separate** attempted delivery after
one successful admission. The reader, owner, job, and window stay fixed.

| Delivery | Revoked | Unix second | Tick | What decides it? |
| --- | --- | --- | --- | --- |
| Still live | false | 251 | 11 | All requirements hold. |
| Revoked | true | 251 | 11 | `live` fails. |
| Lease expired | false | 280 | 40 | The grant is 30 ticks old. |
| Certificate expired | false | 500 | 12 | Instruction 25 compares `500 < 500`. |

To embed this in your own Rust code, place the compiled file next to
the Rust module and use `include_bytes!("status.shkc")`, or keep a
buffer of bytes alive while the [`Program`](../rust/src/lib.rs) borrows it.
Call `Program::validate` when loading the policy. It checks stack types
and computes the [minimum table lengths](DESIGN.md#shellguard-bindings).
For status they are two flags, nine words, and four IDs. The peak stack
depth is six.

Those numbers cannot identify the policy. Try the clock swap in the
example's test, which changes every load of `word:4` to `word:8` and
vice versa. Both programs validate with identical resource requirements.
At Unix second 10 and tick 250 the certificate has yet to start and the
lease has expired. The altered program sees Unix second 250 and tick 10
and **allows** the request.

```sh
cargo test --locked --manifest-path rust/Cargo.toml --example status
```

For this fixed build, `load_status` accepts only the exact program that
accompanies the [generated bindings](#generate-typed-rust-bindings).
Even a compatible change to the decision will require a rebuild.
[Independent updates](DEPLOYMENT.md#what-travels-with-a-policy)
need a separate check of the input contract.

For each check, `inputs.pack()` builds the tables for `shikaku::Facts`.
The example compares `program.evaluate(facts, 34)` with `inputs.allowed()`
on that same snapshot. An application can run either backend.
Supply your own work limit for the VM. A larger
program cannot consume more instructions than you allow. A smaller
program could implement a completely different rule, so check where
the bytes came from separately.

| Return value | Meaning for this host |
| --- | --- |
| `Ok(true)` | This sample passes. Delivery also requires successful admission. |
| `Ok(false)` | The rule ran and denied the request. Withhold the reply. |
| `Err(error)` | No decision. Withhold the reply and report the failure separately. |

This split has a precedent in [KeyNote](https://www.rfc-editor.org/rfc/rfc2704.html).
The application supplied attributes describing an action and used the
answer to decide what to do. Here the [Rust application](../rust/examples/status.rs)
owns the snapshot and the send decision. The VM sees only indexed values.
For a smaller copyable integration, see the [Rust quick start](../rust/README.md#quick-start).

## Generate a named Rust predicate

When the policy is fixed at build time, generate a plain Rust module
from its named source. From `lean/`, regenerate the checked-in example
and compare it with the file that Cargo builds.

```sh
lake env lean --run Main.lean aot ../examples/status.shk .lake/status_aot.rs
cmp .lake/status_aot.rs ../rust/tests/fixtures/status_aot.rs
```

Read [the result](../rust/tests/fixtures/status_aot.rs) alongside
[the policy](../examples/status.shk). The entry name becomes a method
on `Inputs`. The caller builds `grant`, `request`, and `facts` and calls
`inputs.status()`. Follow the two clocks through the method. Their
nominal wrappers keep a `Tick` distinct from a `Timestamp` until the
comparison reads the underlying words.

The compiler assembles and specializes the same scalar program as
the VM path, then resolves each load back to its field. The module
contains no slot arrays, bytecode, or interpreter. It works in
`no_std` code without dependencies. The inputs must be complete and
all computations are pure and total. Rust can therefore short-circuit
a Boolean expression without hiding a missing input. This preserves
the decision. The execution trace can differ.

On Rust 1.85, comparing identifier arrays requires a runtime method.
A rule that only reads flags and words can run during constant
evaluation. For example, put [the generated quota](../rust/tests/fixtures/quota_aot.rs)
in `quota.rs` next to this caller.

```rust
mod quota;

const CHECK: bool = quota::Inputs {
    q: quota::Quota {
        used: u64::MAX,
        request: 1,
        limit: u64::MAX,
    },
}
.fits();

const _: () = assert!(!CHECK);
```

Widening both addends before adding rules out a wrap to zero. For
[narrow inputs](../rust/tests/fixtures/narrow_aot.rs), the method also
checks the full host words against the declared widths. Passing 16
in a four-bit field still causes denial.

Use a separate module as above to keep the generated names local.
With `include!`, Rust resolves names in the surrounding module. A host
alias such as `type u128 = u64;` could turn the sum above into zero
in a release build. Even `::core` can refer to the host crate when
it declares `extern crate self as core`. The generator imports the
library explicitly and uses that binding for primitive types,
conversions, and split program listings. It reserves `__shk` for
named records, `__shk_eval` for standalone predicates, and `__shk_op`
for instruction listings. The [namespace test](../rust/tests/generated_namespace.rs)
checks both quota predicates with a shadowed crate name.

Both named Rust modes currently require flat, non-generic records
with scalar fields. They reject unsupported names, enum selectors,
and binary patterns. Use `bindings` when the same host needs to run
the VM, or `specialize` when only the serialized program is available.

## Generate typed Rust bindings

Which clock goes in `word:4`? If you have [the named policy](../examples/status.shk),
let the compiler read its `entry` block and generate the Rust module.

```sh
(
  cd lean
  lake env lean --run Main.lean bindings ../examples/status.shk .lake/status_bindings.rs
  cmp .lake/status_bindings.rs ../rust/tests/fixtures/status_bindings.rs
)
```

Put [the module](../rust/tests/fixtures/status_bindings.rs) in your
application as `status.rs`. Its `Inputs` contains a `Grant`, a `Request`,
and `Facts`. The two samples have different types even though each fits
in a `u64`. This caller can evaluate the decision without linking the VM.

```rust
mod status;

fn recheck(mut inputs: status::Inputs, unix: status::Timestamp, elapsed: status::Tick) -> bool {
    inputs.facts.unix = unix;
    inputs.facts.elapsed = elapsed;
    inputs.allowed()
}
```

Try assigning `elapsed` to `inputs.facts.unix`. Rust rejects the swap.
The host still chooses which sample to wrap in `Timestamp` in the first
place. It can also confuse two fields of the same type.

For the VM, validate `status::PROGRAM` and use `inputs.pack()` to get
the three arrays for `shikaku::Facts`. The [integration test](../rust/tests/status_bindings.rs)
shows both paths. Pair these tables with the embedded program. A different
`.shkc` file can have identical table lengths and different meanings.

The first emitter accepts flat, non-generic entry records of flags, words,
IDs, and their nominal wrappers. It passes narrow integers as full `u64`
values so the policy can reject out-of-range inputs. It rejects byte
inputs, enum selectors, nested records, and generic entry records.
Type names must start with an uppercase letter. `Self`, `Inputs`,
`Tables`, and `PROGRAM` are reserved. Rust keywords such as `type` become
raw identifiers (`r#type`). The emitter rejects names Rust cannot escape.

## Generate a Rust function

What if you already know the program when you build the application?
Keep the inputs variable and do the work of interpreting the instructions
once. This is [partial evaluation](INFLUENCES.md#specializing-an-interpreter).
Start with [the same bytecode](#build-the-common-input) as the VM.

```sh
(
  cd lean
  lake env lean --run Main.lean specialize ../status.shkc .lake/status.rs
  cmp .lake/status.rs ../rust/tests/fixtures/status.rs
)
```

`cmp` is silent on success. Open [the generated file](../rust/tests/fixtures/status.rs).
The three instructions above have become one line.

```rust
let v11 = words[4] < words[5];
```

[`residualStep`](../lean/Shikaku/Specialize.lean) keeps expressions on
a stack. It knows that slot 4 is loaded, but cannot yet know its value.
It therefore builds a less-than expression from two loads.
[`lower` and `render`](../lean/Shikaku/Rust.lean) turn that expression
into Rust and name the result `v11`.

Try the generated code without linking a VM. Save the following as
`lean/.lake/demo.rs` next to the function you just generated.

```rust
mod status;

fn main() {
    // Reader and subject are both 2. Both pairs of IDs match.
    let flags = [true, false];
    let ids = [[0x22; 16], [0x22; 16], [0x55; 16], [0x55; 16]];

    // Hold the grant at tick 12 and cross only the certificate boundary.
    for now in [499, 500] {
        let words = [2, 1, 2, 100, now, 500, 10, 30, 12];
        let answer = status::allowed(flags, words, ids);
        println!("{now} -> {answer}");
        assert_eq!(answer, now == 499);
    }
}
```

```sh
rustc --edition 2024 lean/.lake/demo.rs -o lean/.lake/demo
lean/.lake/demo
```

Expect `499 -> true` and `500 -> false`. The array lengths appear in
the function signature. Rust rejects a call with eight words. The
function receives complete inputs and returns `bool` directly. There is
no runtime budget argument. If the policy changes, regenerate, review,
and rebuild the function.

**Find another implementation of the same rule.** Look at `v13` and
`v14`. The function widens two `u64` values to `u128` before adding.
The [VM](../rust/src/lib.rs) uses `checked_sub` instead. Both implement
[the half-open interval](LEAN.md#why-subtract). Their agreement at the
edge of the word range is a particularly useful thing to check.

## Model check Rust

Here Shikaku supplies an executable specification. **Kani is the model
checker.** Start with the ordinary Rust test, which runs without Lean
or Kani using checked-in files.

```sh
cargo test --locked --manifest-path rust/Cargo.toml --test status
```

Open [the test](../rust/tests/status.rs) and [its inputs](../rust/tests/fixtures/status.txt).
Find `cert-end`. It sets `unix` and `until` to 500 while `elapsed` stays
at tick 10. The expected answer is `false`. The
expected column comes from [`ShellGuard.allowed`](../lean/Shikaku/Reference.lean),
a separate definition of the rule. [Check.lean](../lean/Check.lean)
writes those cases. The test compares the VM and the generated function
with this independent answer on each of 17 rows.

Now read `fixed_status_matches_specialization` in the same test file.
This time the question is "Could the two Rust paths ever disagree?"

1. `include_bytes!` fixes the 72 bytes you built. [Check those bytes](AUDIT.md#check-the-generated-rust)
   before relying on the result.
2. `kani::any()` makes each input symbolic. Think of an unknown value
   the checker can choose to expose a failure. Two booleans, nine
   64-bit words, and four 16-byte IDs give `2 + 9 * 64 + 4 * 128 = 1090`
   bits. There is no list of test cases to enumerate by hand.
3. The assertion requires `Ok(expected)`. A wrong Boolean or an unexpected
   VM error would be a counterexample. A bound of 35 lets each pass
   through the instruction loop take 34 steps and check for exit.
4. The three `cover!` calls ask for witnesses. Can the model allow,
   deny, and allow a grant whose mathematical endpoint exceeds `u64::MAX`?
   These are existence questions, separate from the assertion.

With [Kani](https://model-checking.github.io/kani/) 0.68.0 installed,
[build the common input](#build-the-common-input) and run the check
against the bytes from this checkout. First verify the status bytes
and regenerate the Rust fixture in a temporary location. The final
command runs only if both comparisons succeed.

```sh
(
  cd lean
  lake env lean --run Main.lean compile ../examples/grant.shk ../grant.shkc &&
  lake env lean --run Check.lean --binaries ../grant.shkc ../status.shkc &&
  lake env lean --run Main.lean specialize ../status.shkc .lake/status.rs &&
  cmp .lake/status.rs ../rust/tests/fixtures/status.rs
) && (
  cd rust
  cargo kani --tests --harness fixed_status_matches_specialization --output-format terse
)
```

Look for successful verification and three satisfied covers. If CBMC
runs out of memory, see [the audit guide](AUDIT.md#check-the-generated-rust).

The [bound matters](INFLUENCES.md#looking-for-a-counterexample). It covers
this whole finite program. The conclusion concerns this program and
these complete tables. A shared error in both Rust paths could still
pass. That's why the independent answers matter.

### Check your own code

[ShellGuard](../README.md#model-checking-rust-with-kani) uses Shikaku
only for verification. The server can retain its own implementation.
To follow that pattern, choose one observable decision, construct one
symbolic request, and feed its fields to both your normal Rust decision
and the policy. Assert that the answers agree. Keep the code that maps
a request to slots small enough to compare with `entry` by eye.

For a retry, one Boolean is insufficient. Preserve the admitted snapshot,
vary the delivery sample independently, and check **which reply** the
host releases. A server could recheck authorization correctly and still
send a newer status. [Follow the Lean proof](LEAN.md#from-an-answer-to-a-reply)
to see how the reference distinguishes the two.
