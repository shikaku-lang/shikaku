# Future work: distribute rules and decide locally

In this proposal, a publisher distributes a reviewed policy to several
services. Each service evaluates the rule locally, using facts it can
establish when it is about to act.

## What do the services need to agree on?

They need the same rule and a shared understanding of each input.
Shikaku already provides a compiler, local evaluation, and an
[experimental interface descriptor](INTERFACE.md). The host would
handle distribution and updates. A policy can then run without
network access, a clock of its own, or mutable global state.

## Check a reader at admission and delivery

A web service accepts a request to read a job's status. A worker
delivers the reply later. In the [status policy](../examples/status.shk),
each service checks that the request still belongs to the original
authenticated exchange and that the grant has not been revoked.

```text
predicate live(facts: Facts) {
    require facts.bound;
    require !facts.revoked;
}
```

Suppose `bound` stays true but the grant is revoked between admission
and delivery. The web service saw `revoked = false`. The worker sees
`revoked = true` and withholds the reply. Both evaluated the same rule
correctly. Reusing the first decision would have disclosed the status
after revocation.

## What travels with a policy?

A security team could review one named policy, compile it once, and
distribute the same bytes to services using different [backends](BACKENDS.md).
[OPA bundles](https://www.openpolicyagent.org/docs/management-bundles)
are a precedent for separating centralized publication from local
evaluation. For Shikaku the smallest useful unit would include:

| Item | What the receiving service checks |
| --- | --- |
| Exact `.shkc` bytes | The format is supported, the whole program validates, and it fits the service's budget. |
| Input contract | The service understands each slot's meaning, type, source, representation, and unit. |
| Audience and operation | An authorized publisher selected this policy for this service and operation. |
| Revision and validity | The revision is eligible to replace the active one and is still fresh under the service's update rules. |

Authenticate those items together. Choose authorized publishers and
acceptable operations locally. A publisher allowed to update status
reads need not be allowed to change command execution. That distinction
is the [access-control question](INFLUENCES.md#martín-abadi-who-speaks-and-with-what-authority)
behind the design.

For example, both `word:4` and `word:8` are unsigned 64-bit values in
[`entry status`](../examples/status.shk). One is Unix time in seconds,
the other a monotonic tick sample. Swapping them passes the VM type
checker. A useful contract says which clock and epoch to use, how to
compare samples across processes, and when to reject an unavailable
sample. Two unrelated machine uptime counters are not a shared clock.

For a fixed policy, [generate Rust bindings](THREE-WAYS.md#generate-typed-rust-bindings)
from the named source. Rust will reject a `Tick` in a `Timestamp` field.
It cannot tell if the host constructed the timestamp from the wrong clock.
The generated module embeds the matching program. Neither bytecode
marker carries the nominal layout. Marker `02` carries [length contracts](GRAMMAR.md#byte-contracts)
so the VM can validate byte comparisons independently of the source.

Two changes illustrate why program identity and interface identity
serve different purposes.

- Tightening a deadline can change the decision while leaving every
  binding intact. The host still needs authorization for the new rule.
- Changing the nominal type of an unused field in the [lease](../examples/lease.shk)
  can change the interface without changing a single instruction.
  Conversely, a new rule can start reading that field. A packer sized
  only for the old program's loads may then omit a required slot.

For independent updates, `Main.lean interface` emits a [canonical
description of the checked entry](INTERFACE.md#experimental-encoding-1).
The host computes its SHA-256 digest. Authenticate the exact code and
the interface digest together. Compare the digest with the one pinned
by the local bindings before activation. Also check the program's loads,
contracts, and budgets against the [installation rules](INTERFACE.md#what-the-installer-must-check).

## Replace a policy between requests

Imagine revision 7 permits a reader and revision 8 withdraws that
permission. A host should never combine the old slot mapping with the
new code. Treat one installed revision as an immutable value containing
the policy, bindings, and chosen evaluator.

1. Verify the candidate and its scope off the request path. Validate the
   bytecode and contract. If specializing locally, [check the result](BACKENDS.md#validate-each-translation)
   before preparing it for use. The service can construct a callable
   from validated operations locally. Authority to publish a policy
   should not grant authority to run arbitrary Ruby or JavaScript.
2. Publish the complete revision in one step. Each decision takes one
   snapshot. Record the revision alongside the decision so that the
   result can be attributed to the rule that ran.
3. If activation fails, keep the previous revision only while local
   freshness rules still permit it. Never authorize using a missing,
   expired, or rejected policy. Persist enough revision information to
   prevent a restart from silently accepting obsolete rules.
4. On delivery, get the currently applicable revision and fresh facts
   again. A cached response is not a cached authorization. Compare
   [the retry example](TUTORIAL.md) and the [independent rule](../lean/Shikaku/Reference.lean).

Local replacement cannot give every service simultaneous revocation.
Define the acceptable delay. An operation requiring immediate revocation
may need an authoritative check coordinated with the effect. A proof
of the predicate cannot close the gap between a check and a later use.

### What if a job is already in the queue?

Suppose a job requires a verified submitter and permission to use the
destination. Revision 7 checks verification on admission and permission
on release. Revision 8 swaps the checks. Each complete revision makes
the same decision on every fixed snapshot.

Now enqueue a job from a verified submitter with no permission.
Revision 7 admits it. Revision 8 releases it. Both stages checked
verification and neither checked permission, even though no fact
changed. The [Lean example](../lean/RevisionBridge.lean) runs both
rules on the finite VM and proves this counterexample.

For this two-stage model, a pending job can safely cross the change
exactly when old admission and new release together imply new admission.
The theorem quantifies over the histories the host allows. It assumes
admission itself has no irreversible effect. Carry the job identity,
bound resources, and revision through the queue. If the implication
is unknown, recheck the complete applicable policy on trusted facts
or restart the job. Coordinate the generation check with the effect
so a concurrent update cannot invalidate it before it takes place.

## A Ruby integration through Rack

Suppose a router resolves `GET /jobs/42/status` to the operation
`jobs.status.read`. A proposed `shikaku-ruby` package could offer
[Rack middleware](https://rack.github.io/rack/main/SPEC_rdoc.html)
that wraps the protected endpoint. It would obtain the authenticated
subject, resolve the job and grant, sample the current facts, and call
the installed policy. Call the endpoint only on an explicit allow.
Report ordinary denial separately from missing facts or evaluator
failure, even when all three withhold the response.

The integration point matters:

- **Before routing**, middleware can check facts already established by
  earlier components. Do not assume the raw path names the operation
  that the application will perform. Even [Rack::URLMap](https://rack.github.io/rack/main/Rack/URLMap.html)
  can split a path between `SCRIPT_NAME` and `PATH_INFO`.
- **After routing**, a Rails adapter can use
  [controller middleware](https://api.rubyonrails.org/classes/ActionController/Metal.html#method-c-middleware)
  on selected actions, or a
  [controller callback](https://guides.rubyonrails.org/action_controller_overview.html#before-action)
  if authentication happens there. Read the
  [router's path parameters](https://guides.rubyonrails.org/action_controller_overview.html#query-parameters-request-parameters-and-path-parameters)
  separately from query and body fields. Bind the operation to the
  selected endpoint and use the same resolved resource for the effect.

The name `jobs.status.read` selects the policy in this example. It is
not a string operation inside Shikaku v0.2. The host maps the resource
to an exact 16-byte job identifier under the agreed contract. If two
routes reach the same protected action, both must go through the check.
A worker that bypasses the web framework needs the same enforcement at
its own point of use.

## A first integration test

Run the same policy in two services. Let one use the Rust VM and the
other a downstream evaluator. Start with the [status vectors](../rust/tests/fixtures/status.txt).
Then test facts and revisions as they change:

| Event | Expected behavior |
| --- | --- |
| Two services use the same revision and snapshot | Both compute the same decision. |
| Only the URL query names a different job | The router-selected job is still the one checked and used. |
| A new policy requires a slot the worker cannot supply | Reject activation of that revision. |
| A grant is revoked after admission | A fresh delivery check withholds the reply. |
| The current revision expires during a publication outage | A stale allow cannot authorize another delivery. |

The first row tests a backend. The other rows test the application
around it. [Proofs of execution](PROVING.md) can carry evidence of a
decision, but the recipient still has to decide whether the policy,
inputs, and time are the ones it accepts.
