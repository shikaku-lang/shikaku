# A borrow checker for authority

A client asks ShellGuard to start a staged command. The reply gets lost.
The client asks again. ShellGuard should be able to say "I know that job"
as often as policy allows, but hand the command to a worker at most once.

**Draft proposal for affine authority.** The sketch below describes
two transitions for one operation. It is not [Shikaku v0.1 syntax](GRAMMAR.md).
The first experiment would be a Lean model, with no changes to the
compiler or VM.

```text
transition commit(request, now) {
    consume approved(plan);
    require matches(request, plan);
    require now < plan.deadline;
    produce pending(plan);
    record spent(plan.job, plan.token);
}

transition handoff(current, now) {
    consume pending(plan);
    if live(plan, current, now) {
        emit dispatch(plan);
    } else {
        suppress;
    }
}
```

Read each block as one rule relating a before state, an input, an after
state, and a list of permitted effects. `consume approved(plan)` matches
an existing approval and binds its immutable contents to `plan`. The
caller cannot supply a plan of its own in place of that approval.
For an authenticated owner, `matches` checks the requested job and ready
token against the plan. The host supplies `now` and `current`. The latter
is a fresh view of the grant, approvals, policy generation, binding, and
supervisor acknowledgment. `live` checks them and the deadline against
the original plan at handoff.

Nothing takes effect while evaluating a rule. A failed `require` rejects
the transition without changing state. A wrong token therefore leaves
the approval available. A successful `commit` leaves two things:

- A **spent record** lets an authorized retry recover the job identity.
  It neither contains the command nor certifies that it ran.
- A **pending handoff** belongs only to the invocation that won the
  commit. It can be used once or abandoned. Recovery cannot recreate
  it from the spent record.

Without the pending handoff, `handoff` is rejected. For its holder,
**both branches succeed**. Both consume the handoff and keep the spent
record. The terminal `if` selects only the effect: `emit` permits a send,
while `suppress` permits none. No resource moves inside the branches.

`emit` describes one attempt to send the plan. It does no I/O. The
host must enforce the transition before acting on it. Copying an effect
description must never give a second caller permission to perform it.

## What we can already check

[Shikaku's independent Lean reference](../lean/Shikaku/Reference.lean#L417-L504)
pairs `.spent` with `.dispatch argv` in the result of `start`.
`exact_start_once` shows that an on-time request for a ready plan gets
the exact arguments and a matching retry gets `.known`, even after expiry.
`spent_stays_spent` covers arbitrary later requests. `rejected_preserves`
shows that a bad first request leaves the plan intact.

In the sketch, that `.dispatch argv` decision corresponds to *obtaining*
`pending(plan)`. The theorem stops before the worker handoff. Two callers
can evaluate the same pure function on the same ready state and both get
`.dispatch argv`. The proof threads the first result into the second call.
Who ensures the host does too?

ShellGuard's [start guard][start] moves out the bytes and marks the plan
spent before returning `Proceed`. The [worker slot][slot] checks the grant
before arming and checks it again just before sending. The [current guard][guard]
covers a live instance and its window. The [durable journal design][journal]
describes a stronger recovery contract. We want to model that distinction.

## What the checker owns

Imagine writing `inspect approved(p)` twice to check a job and its
deadline. Both reads should succeed. Writing `consume approved(p)`
followed by `consume approved(q)` should fail at the second line, even
though the names differ. The resource is the approval for this operation,
not the variable that names it.

Give each transition two contexts:

- **Facts** are ordinary Shikaku values. Predicates can read them any
  number of times. A job ID, a ready token's bytes, and a Boolean saying
  a signature verified are facts.
- **Resources** are claims on particular parts of a protocol instance's
  state. The host supplies the initial holdings. `inspect` borrows a
  projection for a guard. `consume` removes the holding from the remainder
  of the rule. `produce` names a proposed output, unavailable as a new
  input in that rule. Untouched holdings pass through unchanged.

This is *affine*: the holder may lose a right without exercising it.
A linear discipline would require accounting for every input, perhaps
by an explicit discard. Dropping a local handle does not change a shared
record, cancel an operation, or revoke anyone else's access.

Start with one instance, fixed resource slots, and straight-line rules.
The checker can track availability as a set of slot names. Reject a read
after a move, duplicate outputs for one slot, and writes to occupied
slots. With multiple instances, the host must also establish that two
inputs claimed to be independent do not alias the same holding.

Keep resources out of [generic data](TYPES.md#parameterized-data-and-predicates),
wire schemas, and predicate parameters. A decoded `Approval<Job>` could
describe an approval, but could never introduce a holding. [Modes](MODES.md)
answer which arguments are known, not how often a resource may be used.
Do not put moves inside Boolean expressions: the VM evaluates
[every arm of a match](GRAMMAR.md#enum-bindings). Only the selected
transition may change ownership.

## What the checker misses

Consider a proposed delegation rule that consumes one approval and
creates two narrower approvals in different slots. Each input was moved
only once. If each child can independently dispatch the same
operation, the rule has doubled its dispatch budget. Narrowing *what*
a holder can do need not narrow *how many times* it can happen.

For a one-shot operation, transfer the right to one child or make both
children redeem against the same remaining right. The protocol needs a
conservation proof even when every transition passes the local checker.

### Count attempts, not receipts

Fix one [operation ID][operation]: a client nonce in a submission window
bound to the guard instance, service, account generation, and enrolled
owner. Bind the first accepted request to one canonical intent and one
immutable job reference. A new login, a new attempt, or a policy change
does not create another right for that ID. Reject conflicting intent.

For each prefix of a history, let `U` be one if admission is still unused
and zero otherwise. Let `A` count approvals, `H` pending handoffs,
and `D` actual attempts to send the plan so far. Count holdings across
**all** holders, including the live committer. Start with
`(U, A, H, D) = (1, 0, 0, 0)`. The first model collapses reservation
and staging into one admission step. A reserved but unfinished operation
would need its own term in a more detailed model.

| Step | Required holding | Change on success |
| --- | --- | --- |
| Admit the exact plan | Unused admission | Decrease `U` by one and increase `A` by one. |
| Commit start | Approval | Decrease `A` by one and increase `H` by one. Record spent. |
| Attempt handoff | Pending handoff | Decrease `H` by one and increase `D` by one, even if the outcome is unknown. |
| Cancel before commit | Approval | Decrease `A` by one. Never reopen admission. |
| Suppress after commit or lose the committer | Pending handoff | Decrease `H` by one. Keep the spent record. |
| Inspect, reject, or recognize a retry | None consumed | No change to the counts. |

The proposed invariant is

```text
U + A + H + D <= 1
```

Initially the sum is one. Each of the first three steps moves one unit
from one count to another. Cancellation and suppression remove a unit.
The last row preserves the sum. By induction every prefix satisfies the
bound. Since the counts are nonnegative, `D` is at most one.

Count send attempts in the trace independently of what the host reports.
Setting `sent = true` twice gives the same final state as setting it once.
The admission rule must consume `U` even if the plan is later lost.
No transition may recreate it. The two-child rule fails because it
replaces one unit with two.

The bound alone would accept a system that always denies or sends the
wrong command. Also prove that every dispatch follows a matching commit,
carries the exact admitted plan, and satisfies `live` at handoff. Exhibit
a successful trace with a lost reply and an authorized retry. This is
an at-most-once claim per operation, not a promise that a command runs
or that its external effects happen exactly once.

### A failed final check is terminal

Suppose we wrote `require live(plan, current, now);` before an unconditional
`emit`. Compare the counts for one operation:

| Event | With `require`: (H, D) | With `suppress`: (H, D) |
| --- | --- | --- |
| Commit | (1, 0) | (1, 0) |
| Final check returns false | (1, 0) | (0, 0) |
| Authorization becomes valid again | (1, 0) | (0, 0) |
| Retry handoff | (0, 1) | (0, 0) |

Both histories satisfy the count bound. Even requiring `live` at every
send misses the bug: the retry happens when `live` is true.

Prove a separate property for each operation ID. When the holder invokes
`handoff` with `live = false`, the step must send nothing and leave the
operation spent with `U = A = H = D = 0`. No later step can dispatch it.
Prove this by induction on the remaining steps: none can create a holding
from zero, and a send requires `H = 1`.

### Connect a trace to a running host

The host must make each race look like one ordering of these steps:

1. Serialize admission and commit for the same operation. Two evaluations
   can propose the same change. Only the winner may take the handoff.
2. If recovery is in scope, persist the spent decision before sending.
   Treat a recovered decision as evidence for lookup only. Never restore
   an older approval or let a second guard act on a copied snapshot.
3. After any blocking work, serialize the final live check and nonblocking
   handoff with cancellation and revocation. The host must consume the
   handoff as part of that decision. It cannot discard a false result
   and try again with fresh facts. If interrupted, never restore it.

For example, commit at tick 39 and finish writing the journal at tick 40,
the exclusive deadline. The operation stays spent with zero dispatches.
A retry can discover that decision but cannot rescue the launch.

## A unique request can still be stale

Suppose Alice queues input for a terminal, detaches, and becomes its
driver again. The same owner, terminal, and unexpired certificate all
match. There is only one copy of the old input, and nobody has used it.
It must still be discarded: Alice's second turn as driver has a different
generation.

Conversely, [ShellGuard's terminal protocol][terminal] preserves the
driver's tenure across a verified path handover. Already admitted input
survives. A record still awaiting admission on the old path fails the
attachment epoch check. One global version number would conflate these
two decisions.

Keep three questions distinct: who still holds a right, when does it
expire, and has the authority withdrawn or replaced it? In a
[C-list](GENERICS.md#other-use-cases), several holders might legitimately
share a capability to a revocable object. The right to launch once can
live behind that object. Its references need not all be affine.

## Precedents

[Martín Abadi](INFLUENCES.md#martín-abadi-who-speaks-and-with-what-authority)
asks whose statements a service accepts and for what purpose. Even after
we accept an issuer's statement, we still need to decide whether using
it leaves anything for the next request.

- [Garg et al.][linear] combine principal-indexed affirmations with
  consumable assumptions. [Bowers et al.][credentials] explain why a
  single proof cannot police reuse across proofs. Their ratifier plays
  the role of an authority that remembers consumption.
- [Bugliesi et al., section 2.1][affine] separate copying a message
  from reusing the logical premise needed to act on it. That is the
  distinction between copying a ready token and spending an approval.
- [VerusSync, section 3.4][verus] turns a global transition system into
  local exchanges of tracked proof tokens. Its [sharding strategies][shards]
  distinguish borrowing (`have`), consuming (`remove`), and producing
  (`add`). The [proof tokens disappear at runtime][erasure]. The real
  state and synchronization that justify those exchanges must remain.
- [Mark Miller's account of Redell's caretaker][caretaker] illustrates
  revocation by interposing on access to an object. Revoking that path
  cannot withdraw independent references to the object.

## First experiment and review questions

1. Define a small `Step` relation and histories in Lean, independent of
   the compiler and VM. Prove the count bound, plan identity, live check,
   and successful retry example above. As negative controls, try to
   restore a handoff on recovery and to admit the same operation twice.
   Each change should admit a history with two dispatches.
2. Give the fixed-slot checker a separate soundness statement: an
   accepted rule cannot use an input after moving it. Check the
   two-child example *passes* this test and *fails* conservation.
3. Compare a host step against the independent relation. For event `e`
   and external facts `f`, require:

   ```text
   (project(after), observed_effects) ∈ Step(project(before), e, f)
   ```

   The projection includes the spent record and any outstanding handoff.
   Observe attempts at the worker boundary, including failures. Use Kani
   on a bounded Rust model for two racing starts, expiry during commit,
   and the retry history above. Use the pending right and the facts at
   the handoff call to identify a failed final check. Do not rely on the
   host reporting suppression. A host that rejects the call and keeps
   the right must fail this test even though it passes the count bound.
   [A fixed-program check](DESIGN.md#which-parts-are-checked) would not
   establish refinement for arbitrary concurrent histories.

Two decisions can wait for those results:

- Do we need transition syntax at all, or can Shikaku predicates supply
  the guards while Lean specifies the exchanges and Rust owns the slots?
- Should dropping a pending handoff require an explicit suppression
  record for auditing, even when silent loss is safe for the count bound?

[start]: https://github.com/iqlusioninc/shellguard/blob/1a841b72135d3906f598b8f3b0d368472619119c45c79f8fe6f570b985beeaa1/shellguard-server/src/jobs.rs#L748-L769
[slot]: https://github.com/iqlusioninc/shellguard/blob/1a841b72135d3906f598b8f3b0d368472619119c45c79f8fe6f570b985beeaa1/sgd/src/slot.rs#L282-L318
[guard]: https://github.com/iqlusioninc/shellguard/blob/1a841b72135d3906f598b8f3b0d368472619119c45c79f8fe6f570b985beeaa1/shellguard-server/src/jobs.rs#L1-L18
[operation]: https://github.com/iqlusioninc/shellguard/blob/1a841b72135d3906f598b8f3b0d368472619119c45c79f8fe6f570b985beeaa1/docs/JOBS.md#L122-L175
[journal]: https://github.com/iqlusioninc/shellguard/blob/1a841b72135d3906f598b8f3b0d368472619119c45c79f8fe6f570b985beeaa1/docs/JOBS.md#L239-L252
[terminal]: https://github.com/iqlusioninc/shellguard/blob/1a841b72135d3906f598b8f3b0d368472619119c45c79f8fe6f570b985beeaa1/docs/AUTHORITY.md#L88-L141
[linear]: https://www.cs.cmu.edu/`fp/papers/esorics06.pdf
[credentials]: https://www.cs.cmu.edu/`fp/papers/ndss07.pdf
[affine]: https://www.dais.unive.it/`calzavara/papers/post13.pdf
[verus]: https://www.microsoft.com/en-us/research/wp-content/uploads/2024/09/Verus.pdf#page=7
[shards]: https://verus-lang.github.io/verus/state_machines/strategy-reference.html
[erasure]: https://verus-lang.github.io/verus/guide/erasure.html
[caretaker]: https://www.erights.org/talks/thesis/markm-thesis.pdf#page=87
