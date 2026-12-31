# Future work: what could a caller prove?

Suppose a caller runs a policy and sends the result to a service.
A *proof of execution* would let the service check that a particular
program produced that result on the inputs covered by the proof.
What would the service need to know before acting on it?

## What claim should the service accept?

The service chooses the rule and decides which facts it trusts.
Some facts might stay private. In that case the proof still has
to connect the hidden inputs to the particular request and to a
source the service accepts.

These are proposed experiments. Shikaku currently generates [Rust](THREE-WAYS.md)
and [WebAssembly](WASM.md). It has no zkVM, SAW, or circuit backend.

## Check a grant without revealing its start

At tick 39 a caller says, "My grant is still valid." Could the service
check that claim without learning when the grant started? The
[grant policy](../examples/grant.shk) checks that the grant has
started and its age is less than its lifetime. In the compiler's
core syntax, the three words hold the start tick, lifetime in ticks,
and current tick.

```text
(within word:0 word:1 word:2)
```

A proof that *some* start and lifetime work would be useless. Anyone could
choose the current tick and a lifetime of one. The service needs the
decision for **a grant it recognizes**, at a time it accepts, for this
request.

## First experiment: a RISC Zero guest

Start with public inputs to test the boundary. From `lean/`, after
`lake build`, generate a Rust function for the fixed grant:

```sh
lake env lean --run Main.lean compile ../examples/grant.shk ../grant.shkc
lake env lean --run Main.lean specialize ../grant.shkc .lake/grant.rs
```

A small [RISC Zero guest](https://dev.risczero.com/api/zkvm/) could
read the three words, call `allowed([], [start, width, now], [])`, and
write the words and the Boolean answer to its public output, the journal.
Compile the guest to a RISC-V ELF with the guest toolchain. That makes
the generated Rust the policy implementation. There is no Wasm engine
or Shikaku instruction loop inside this guest.

The verifier would supply the expected image ID to
[`Receipt::verify`](https://docs.rs/risc0-zkvm/latest/risc0_zkvm/struct.Receipt.html#method.verify),
then decode the journal exactly and compare its inputs with the requested
ones. Require a production proof, with development mode disabled. A valid
receipt for `(10, 30, 40, false)` is evidence of **denial**. Only
`(10, 30, 39, true)` should authorize the test request at tick 39.
Test both receipts, a different image, and a stale request.

For private inputs, change the statement before hiding the words:

1. The service selects a trusted issuer, audience, request, fresh
   challenge, and tick. The guest verifies an issuer-authenticated grant
   and checks its scope against that request. It takes the start and
   lifetime from the very bytes it authenticated. These checks would
   live in the guest wrapper; Shikaku v0.2 cannot verify a signature.
2. The guest publishes the decision and the context it checked, including
   the issuer identity, audience, request, challenge, and tick. The
   verifier matches them to its own expectations and consumes the
   challenge once. If the grant requires a particular holder, also
   require evidence from that holder bound to the challenge and request.
3. Check what the public result implies. A service allowed to choose
   arbitrary ticks and ask repeatedly could narrow down the expiry
   even with perfect hiding of the witness.

As with a [locally evaluated policy](DEPLOYMENT.md), the recipient
must still check that the policy revision is current.

A second guest could embed the [Rust VM](../rust/src/lib.rs) and accept
`.shkc` as input. One image could then serve many policies. Its image ID
would identify the interpreter, **not the policy**. The guest must
validate the bytes, compute a digest of exactly the bytes it executes,
and publish that digest. The verifier must match it to an approved policy
and input layout. Reject missing facts, VM errors, and exhausted budgets.

Compare the two guests on the same [status policy](../examples/status.shk)
and inputs. Measure guest cycles, proving time, receipt size, and
verification time with the same receipt format and hardware. Specializing
removes dispatch but requires a new image for each policy. Measure before
writing a RISC-V backend.

## Three representations of one rule

| Representation | Question | Example |
| --- | --- | --- |
| Shikaku's typed intermediate representation (IR) | What Boolean should I compute? | `.within (.word 0) (.word 1) (.word 2)` |
| SAWCore | Do these two definitions agree for all inputs? | Compare unsigned subtraction with a widened endpoint. |
| Algebraic intermediate representation (AIR) | Which execution traces satisfy the constraints? | Check two equations and range constraints for a grant. |

These are separate uses of the rule, not three compiler passes.
[`specialize_correct`](../lean/Shikaku/Specialize.lean) connects the
typed expression to the Lean VM. It does not cover the Rust printer,
a compiled guest, or the [Wasm binary](WASM.md#how-to-prove-the-result).
A receipt for the right binary cannot establish that the compiler
translated the intended rule correctly.

[SAWCore](https://galoisinc.github.io/saw-script/master/saw-user-manual/overview.html)
is SAW's dependently typed language for terms, proof obligations, and
proofs. We could start with two Cryptol functions over 64-bit words.
In pseudocode, one tests `start <= now && now - start < width`. The
other tests `start <= now && now < start + width`, widening to 65 bits
**before** addition. SAW translates Cryptol into SAWCore. Agreement of
two models checks the arithmetic. Checking emitted code also requires giving
SAW the implementation's semantics, for instance by symbolic execution.

An [AIR](https://docs.rs/winter-air/latest/winter_air/trait.Air.html)
describes a table of field elements using polynomial constraints,
including conditions at boundaries and across rows. In a zkVM the
machine's circuit already accounts for instruction execution. A direct
Shikaku backend could instead constrain the policy itself. It would need
a trace layout, a way to fill it, and a proof that the constraints
characterize the intended answer.

## Two witnesses for a grant

Write `start`, `width`, and `now` for the three words, in ticks.
[`Grant.decision_iff`](../lean/Shikaku/Grant.lean) says the fixed
four-instruction program accepts exactly when
`start <= now < start + width`, using mathematical addition.

Here the grant fixes `width`. The prover supplies two auxiliary values
to justify a decision about that grant. In the
[lifetime construction example](WITNESSES.md#how-long-must-a-grant-last),
the issuer may choose `width` itself. That witness becomes part of the
grant. A verifier must never replace a supplied lifetime with a longer
one to make an expired grant pass.

For an accepted grant, `age` counts elapsed ticks. The current tick
uses one more tick of the lifetime. Call the number of valid ticks
*after* this one `left`. A witness generator can compute both:

```text
age  = now - start
left = width - age - 1
```

The constraints must work even if the prover chooses the witnesses
some other way. Rearrange the two subtractions into sums:

```text
start + age    = now
age + 1 + left = width
```

At tick 39, start 10 and width 30 give age 29 and left 0. At tick 40
the second equation would require left to be -1. A field has a -1,
so **the equations alone would accept the expired grant**.

Range-check all five values as unsigned 64-bit integers. For this
model take a prime field of order `p >= 2^65`. The largest left side
is `(2^64 - 1) + 1 + (2^64 - 1) = 2^65 - 1`. Both sides of each
equation are below `p`, so field equality implies integer equality.
Nonnegative age gives the lower bound. Nonnegative left gives
`age < width`, hence the strict upper bound. Conversely, those bounds
make both computed witnesses fit. This also rejects a zero lifetime.

This is a model of an **accepting** row. It leaves the range checks
to be implemented. For a smaller field, one option is to split words
into range-checked limbs and constrain the carries. Prove the bounds
again for the chosen limb size. To compile a negated grant test, the
backend must also constrain the false case. A prover's failure to
supply an accepting witness is not evidence of denial.

For a full expression `e`, facts `f`, and a claimed Boolean result
`b`, the target theorem is:

```text
eval(e, f) = b  iff  there exists a trace satisfying constraints(e, f, b)
```

The forward direction justifies a witness builder. The reverse must hold
for **every** satisfying trace. [Clean](https://github.com/Verified-zkEVM/clean)
is a Lean circuit language worth trying on this one rule before choosing
a concrete AIR. Keep this experiment separate from the compiler.

## What can run in parallel?

[Snarky](https://github.com/o1-labs/snarky) targets rank-1 constraint
systems (R1CS). The useful idea here is separating the computation
of witnesses from the constraints on them. In our example, computing
`left` as written depends on `age`. Once the row exists, both equations
can be checked independently. Separate requests offer another source
of parallel work.

In [`status`](../examples/status.shk), the job and window comparisons
are independent. Their conjunction needs both results. A Lisp-like
tree makes those dependencies easy to see.
If sharing repeated checks matters, try a graph with one node per
distinct expression. Neither the notation nor generating a sequential
RISC-V guest promises parallel execution. A prover can, for example,
extend separate trace columns in parallel even if the guest computed
their values sequentially.

## What does the verifier learn?

A constraint system by itself makes no promise of secrecy.
[RISC Zero describes](https://dev.risczero.com/proof-system/proof-system-sequence-diagram)
adding private noise to trace columns during proving. This differs
from the public challenges derived from the transcript, and from letting
a third party randomize a finished proof. Other implementations have
their own requirements: [Plonky3's hiding FRI scheme](https://docs.rs/p3-fri/latest/p3_fri/struct.HidingFriPcs.html)
also requires hiding commitments and fresh, unpredictable randomness.

Review the selected protocol, receipt format, and public context together.
A stable grant identifier in a journal links uses, even when all private
columns are hidden. Check whether observable proof sizes or timing reveal
anything more. For a post-quantum requirement, include the outer proof
and the credential signature in that review. RISC Zero's optional
[final compression step](https://dev.risczero.com/api/recursion) adds
[pairing assumptions](https://eprint.iacr.org/2016/260) that a STARK
alone does not require.
