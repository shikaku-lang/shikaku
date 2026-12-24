# Effects and attenuation

A macaroon permits reads of job 7 before tick 100. Its holder appends
`ExpiresAt(200)`. Can the holder now read job 7 at tick 150?

This predicate from [the caveat example](../examples/caveat.shk)
already compiles in Shikaku v0.1.

~~~rust
predicate satisfied(c: Caveat, r: Request) {
    require match c {
        Caveat::ReadOnly => r.is_read,
        Caveat::ExpiresAt(deadline) => r.now < deadline,
    };
}
~~~

At tick 150 the first call returns false and the second returns true.
An application can still get the wrong answer by collecting caveats
in a map and keeping the last value for each key. That replaces 100
with 200. Checking **both** deadlines requires `now < 100` and
`now < 200`, so the original limit holds.

**Draft proposal.** Let applications define what a caveat means. Give
Shikaku control over how caveats combine. Start with three properties
that we can study without changing the [grammar or VM](GRAMMAR.md):

- **Effect soundness:** a program can only use operations in its
  statically inferred set. Start by tracking which inputs it may read.
- **Attenuation:** appending a restriction cannot authorize a request
  its parent denied. Prove this once for the composition rule.
- **Noninterference:** a restriction must not let a reader distinguish
  private inputs that the parent kept indistinguishable.

Both versions of the service could propose only `Read`. An effect
checker that knows just the operation name accepts both. We need the
second property to tell them apart.

## Why put effects in an authorization language?

A ShellGuard status reader can learn that job 7 finished. It must never
be able to start the job. A service loading a policy would like to check
that limit **before it knows the job, the reader, or the time**.

Suppose the service admits a transition with the following interface.
This and all further Shikaku sketches are proposed syntax.

~~~text
transition deliver(grant: Grant, request: Request, facts: Facts)
    effects { ReadStatus }
{
    require status(grant, request, facts);
    emit ReadStatus(request.job);
}
~~~

The [existing predicate](../examples/status.shk) answers whether the
request qualifies. The proposed `emit` describes a permitted action.
Evaluating the transition performs no I/O. The trusted host decides
whether to act, on which job, and when to recheck permission.

Suppose a maintainer adds a call to a helper that restarts a stalled
worker. The compiler should reject the change at the caller's boundary,
even if the restart is rare. A possible diagnostic:

~~~text
error: deliver may propose Dispatch
  via deliver -> refresh -> restart
  declared: { ReadStatus }
  inferred: { ReadStatus, Dispatch }
~~~

Changing the declaration should not be enough to get the policy loaded.
The service independently sets the ceiling for this entry point.
A credential can describe its requirements; it cannot set that ceiling.

### Infer what a program may do

Keep two sets separate. `reads` describes input slots the evaluator may
load. `proposes` describes action kinds in a successful decision. Reading
`request.job` does not give the caller permission to read that job's
status. Today's Boolean predicates have an empty `proposes` set.

For a fixed vocabulary of actions, infer the two sets from the checked
program. A literal contributes nothing. A field load contributes one
slot. An action contributes its kind and the reads of its arguments.
Take the union over operands, all alternatives, and called definitions.
Resolve parameter projections at the call site. The [grammar](GRAMMAR.md#text)
forbids recursion, so we can analyze helpers before their callers.

For actions, the proposed loading rule is:

~~~text
inferred(program) ⊆ declared(entry) ⊆ permitted(service, entry)
~~~

Check the untrusted program itself, or a proof tied to its exact contents.
A signed declaration alone cannot establish that the body respects it.
The host must fix the meanings of the action tags and input slots.

Let `kinds(d)` collect action tags from a decision `d`. The proposed
soundness theorem quantifies over every program `p` accepted by the
checker and every input `x`:

~~~text
evaluate(p, x) = ok(d) -> kinds(d) ⊆ inferred(p)
~~~

Prove it by induction on the checked program. A selected arm contributes
a subset of the union, and a call inherits its callee's bound. Rejection
and evaluation errors must yield no actionable result.

A set forgets arguments, order, and multiplicity. Two calls to
`Dispatch` still infer just `{Dispatch}`. A service needs additional
rules to limit which jobs may run, how often, or in what order.

## Give a caveat a veto

For first-party caveats we can do better than letting each application
implement an authority transformer. Give a caveat a fixed request and a
read-only view of approved facts. It may answer one question: does this
request satisfy the additional condition?

Let `p` be the policy already attached to the credential, `c` the new
condition, `q` the complete requested action (including its target and
arguments), and `f` a trusted snapshot such as the authenticated subject
and current time. Write `allows` for the policy decision after recognition
and authentication. The service chooses which parts of the request and
facts the caveat sees through `view`. The verifier owns the conjunction:

~~~text
allows(append(p, c), q, f) =
    allows(p, q, f) && satisfied(c, view(q, f))
~~~

A true result requires the left operand to be true. That gives us the
desired theorem for **any** interpretation of the new condition:

~~~text
allows(append(p, c), q, f) -> allows(p, q, f)
~~~

Apply the implication once per appended condition, starting at the end
of the list. The empty suffix leaves the policy unchanged. This proves
the claim for every finite suffix, even if a condition always returns
true. A condition that always returns false denies everything. Neither
case proves the application chose a useful restriction.

### Keep the parent decision fixed

The implication need not hold if appending a caveat changes what the
parent sees. Enforce these conditions at the verifier boundary:

- Preserve the root grant and every earlier check. Do not let a later
  caveat overwrite an earlier field or choose another grant.
- Keep the request and facts fixed for the whole decision. A condition
  may test the authenticated subject. It cannot introduce a new subject,
  supply evidence to an earlier check, or rewrite the proposed action.
- Give a caveat no way to propose an action. Only the verifier combines
  its answer with the parent. Never interpret a failed check as a reason
  to try a more privileged fallback.
- Recognize the complete credential, authenticate its ordered contents,
  and reject unsupported caveats, missing inputs, and exhausted budgets.
  An error must not turn a missing check into success.

A condition may use `or` or negation internally. Even `true` cannot
rescue a denied request. Allowing the holder to choose `or` *between*
the parent and child would immediately invalidate the proof.

This is a theorem about the meaning of an authenticated policy. It does
not compare two byte strings using the same tag. The [macaroon
sketch](MODES.md#start-from-the-verifier) authenticates the ordered list,
so appending changes the tag. A theorem about the complete verifier must
also connect the bytes to that list and its original grant.

Keep third-party discharges out of the first proof. A discharge should
satisfy the specific obligation that named its issuer. We would need to
specify how evidence is bound to the presentation and how to recover
evidence for the parent obligations. Reusing identical discharge bytes
for both presentations is not a sound assumption.

### Two directions for one verifier

[Issuance](MODES.md#what-a-proof-would-have-to-establish) asks whether
constructing a credential from requested claims succeeds only when the
verifier accepts those claims under the supplied facts. Attenuation asks
whether accepting a derived policy implies the parent allowed that very
request. One property validates construction. The other limits delegation.

For the opening example, assume the root grants reads of job 7 only.
All reads use the same clock and both deadlines are exclusive.

| Request | Parent: before 100 | Append before 200 | Append before 50 instead |
| --- | --- | --- | --- |
| Read job 7 at 49 | Allow | Allow | Allow |
| Read job 7 at 50 | Allow | Allow | Deny |
| Read job 7 at 150 | Deny | Deny | Deny |
| Read job 8 at 49 | Deny | Deny | Deny |

The first row rules out a verifier that always denies. The second tests
the strict endpoint. The third catches replacement of the earlier
deadline. The fourth catches a change of object without a change of
effect kind.

## Attenuation does not imply confidentiality

Suppose the owner's identity is private. The [status
policy](../examples/status.shk) needs `grant.owner` to check that the
reader is a different principal. Imagine letting a holder append this
first-party caveat using those same inputs:

~~~rust
require grant.owner < grant.reader;
~~~

Both operands are [ordered words](TYPES.md#how-the-frontend-checks-a-predicate).
Hold the request fixed and let all other checks pass:

| Owner | Reader | Parent | With caveat |
| --- | --- | --- | --- |
| 1 | 2 | Allow | Allow |
| 3 | 2 | Allow | Deny |

The caveat proposes no action and only removes permission. The reader
still learns whether the owner's number is below 2. A denial is an
observation even when it carries no explanation.

### Give each caveat its own input boundary

Check `reads(c)` against the service's allowance for the caveat,
independently of the parent's. In the status layout the verifier may
load the reader and owner from word slots 0 and 1. A caveat allowed
only the reader must fail validation if it loads slot 1, even through
a helper. Pass only the approved projection to the evaluator.

The host must also show that changing private inputs preserves the
view. An allowed flag computed as `owner < reader` would disclose
exactly the same bit without loading the owner in the caveat.

### Compose the proofs

Compare two runs with the same public exchanges and the same caveats.
Assume the parent produces identical reply bytes. At admission and each
delivery, prove that the two views agree on every slot in `reads(c)`.
On total inputs, the proposed reads lemma gives equal caveat decisions.
For each attempt, keep the parent's reply if the caveat passes at both
admission and delivery. Otherwise use a fixed denial for that query.
Induction over the caveats preserves equality of the entire transcript,
including retries.

[`reader_noninterference`](../lean/Shikaku/Reference.lean#L252-L267)
already gives equal parent transcripts for different staged plans.
[`history_noninterference`](../lean/Shikaku/Reference.lean#L317-L324)
also permits private uploads between the same public exchanges.
Both fix the grant and deadline. Neither proves owner privacy. The
table compares different grants with identical parent decisions, a
separate test of what the caveat can reveal.

## When does a framework need a proof?

Suppose a framework wants to combine deadlines once at load time rather
than check them all at each request. It could represent authority by a
value of type `A` and implement a specialized `restrict` operation.
Calling an operation `Restrict` does not establish what it does.

The framework must supply a meaning for its values and a proof about
the implementation. For an authority `a`, constraint `c`, request `q`,
and facts `f`, the minimum law for a successful restriction is:

~~~text
restrict(a, c) = ok(b) ->
    (allows(b, q, f) -> allows(a, q, f))
~~~

If this operation replaces ordinary conjunction as an optimization,
require equivalence in both directions. For deadlines `d` and `e` the
earlier one suffices because

~~~text
now < min(d, e)  iff  now < d && now < e
~~~

The minimum is at most each deadline, and is itself one of them. These
two facts give the forward and reverse implications respectively.
Keep the original order and bytes for authentication.

A future checker could distinguish `Grant<A>` from `Restrict<A>`.
Only a trusted issuer may create a grant. A caveat could use a certified
restriction on the authority it received, but could neither construct
a replacement grant nor return an unrelated one.

This is what a proof-carrying effect definition could buy us: prove a
framework operation once, then compose checked operations. A Lean proof
about a model does not certify a native implementation without a link
between them. Start with conjunction; defer an extension interface until
a second application needs one.

## First experiments in Lean

1. **Prove the veto rule.** Start from [the compiled caveat
   theorem](../lean/Shikaku/Caveat.lean#L56-L62). It proves the decision
   for one caveat with arbitrary padding. Fold the individual checks
   into a root decision and prove the suffix theorem above. Check the
   four rows and show that keeping only the last deadline fails at 150.
2. **Infer reads.** Define `reads` over
   [typed expressions](../lean/Shikaku/Core.lean#L52-L76). A slot is a
   table kind and index, so `flag:0` and `word:0` differ.
   Prove by structural induction that two total inputs agreeing on
   `reads(e)` give the same value for `e`. At a load, use agreement on
   that slot. At a composite expression, agreement on the union implies
   agreement on each child.
3. **Check the bytecode boundary.** Scan the
   [load instructions](GRAMMAR.md#bytecode) of a validated program and
   reject any slot outside the host's input allowance. Prove that every
   VM load is covered. The existing
   [specialization theorem](../lean/Shikaku/Specialize.lean#L137-L142)
   relates decisions on total inputs. Equality of decisions alone cannot
   prove which slots a machine touches.
4. **Preserve reader observations.** Test the two owners above. Reject
   the owner load, then try the allowed comparison flag above.
   The second case must fail the view proof. For the Rust VM, also
   account for missing inputs and budget errors. Fix the layout and
   budget across runs and compare denials as well as successful bytes.
   This claim excludes timing.

The [enum lowering](ENUMS.md#lowering-one-match-to-shikaku-v01-bytecode)
makes the distinction testable. `ReadOnly` ignores the deadline, yet
the VM evaluates both arms. The example loads `flag:0`, `flag:1`,
`word:0`, and `word:1`. Supply public padding for inactive fields.
A result that cannot depend on a secret is a different claim from a
machine that cannot load it.

## Where the boundary belongs

[The affine proposal][authority] asks whether a launch approval can be
spent twice. Effects bound which operations a transition may propose.
Attenuation compares one request across two policies. Local ownership
checks, a conservation proof over histories, and a host that serializes
competing starts address reuse. None follows from an action label.

For the first experiment, keep the VM pure and the sets finite. Defer
handlers, resumptions, and polymorphic effect rows. Before extending
the language, answer two questions:

- If the only result is a Boolean, do a checked input layout and a
  library for composing restrictions suffice?
- If transitions return actions, can a closed [sum type](ENUMS.md)
  express each entry's limit? Add effect inference only if composing
  helpers across entry points makes that interface hard to maintain.

## Prior art

- [Martín Abadi](INFLUENCES.md#martín-abadi-who-speaks-and-with-what-authority)
  asks whose statements carry authority. [Abadi and Fournet][history]
  also consider how earlier execution affects current rights.
  [Skalka, Smith, and Van Horn, section 10.2][traces] apply trace
  effects to that question. Plain sets deliberately forget order.
- The [Macaroons verifier][macaroons] checks predicates against the
  request context. [Biscuit's block scoping][biscuit] prevents
  later blocks from supplying facts to earlier checks by default.
- [Lucassen and Gifford][fx] give the conservative bound behind the
  inference rule. [Koka][koka] shows how to express polymorphism over
  effects if we eventually need it.
- [Sabelfeld and Myers, section II.G](https://www.cs.cornell.edu/andru/papers/jsac/sm-jsac03.pdf#page=4)
  explain noninterference as a comparison of observations across runs.

[authority]: https://github.com/shikaku-lang/shikaku/pull/19
[history]: https://www.microsoft.com/en-us/research/wp-content/uploads/2017/01/access-control-based-on-execution-history-ndss.pdf
[traces]: https://doi.org/10.1017/S0956796807006466
[macaroons]: https://theory.stanford.edu/~ataly/Papers/macaroons.pdf#page=7
[biscuit]: https://doc.biscuitsec.org/reference/datalog.html
[fx]: https://research.ibm.com/publications/polymorphic-effect-systems
[koka]: https://www.microsoft.com/en-us/research/publication/koka-programming-with-row-polymorphic-effect-types/
