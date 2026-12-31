# Shikaku's design philosophy

**Describe what makes an answer right. Leave the answer blank.**

A service has used 90 bytes of a 100-byte quota. Can it accept 10 more?
How many bytes could it accept? What program could answer that second
question for every account?

All three questions start with the same [rule](../examples/quota.shk).

```rust
predicate fits(q: Quota) {
    require q.used + q.request <= q.limit;
}
```

With all three values supplied, the answer is `true`. Leave the request
blank and every whole number from 0 through 10 is a solution. Ask for
the largest and we have a reason to choose 10. That last requirement
matters. A procedure that always offers zero whenever the account is
within quota can satisfy the original rule and be perfectly useless.

## Every Shikaku program is a predicate. Every non-Boolean output is a witness.

A *witness* is a value we can put back in the blank to make the predicate
true. Once we fix the other inputs, computation becomes the problem of
finding such a value. We might calculate it directly, search for it,
or accept a proposal from someone else. The same rule checks all three.
If we promise the largest answer, we owe a second argument that no
larger value fits.

Shikaku v0.2 runs the check. We want the compiler to derive a way to
find answers from the same rule. The idea has roots in
[logic programming](INFLUENCES.md#logic-programming-types-and-modes).
In an authorization language it raises a particularly important question.

### Who gets to leave which input blank?

Suppose the client requests 11 bytes. Leave the limit blank and a solver
can make the request fit by choosing 101. That's a good answer to
"What quota would I need?" Only the service can say which quota applies.

The same distinction governs [credential issuance](MODES.md). If Alice
asks for read access before tick 100, the issuer must produce bytes
that preserve both restrictions. A credential with no deadline could
pass a test read at tick 99 and still give away too much authority.

**The choice of what to leave blank is itself a policy decision.**
Name the facts the host fixes and the choices the caller delegates to
the builder. A solution to a different request proves nothing about
this one.

### The meaning of a grant determines how much authority it confers

Compare grants across requests and future facts. Can the issuer
offer a grant that permits [only the unavoidable uses](LEAST_AUTHORITY.md)?

Two credentials can [permit exactly the same uses](LEAST_AUTHORITY.md#can-two-combinations-give-different-answers)
while differing as bytes. State [which kind of agreement](WITNESSES.md#what-does-deterministic-mean)
the protocol requires.

### The witness can itself be a program

Leave the procedure blank. Can we find one program, before we see any
account, that gives the largest acceptable request whenever one exists?

First check `used <= limit`. Otherwise even zero fails. Subtracting
`used` from both sides of the quota rule now gives the whole solution
set, including its greatest member.

```text
0 <= request <= limit - used
```

We have solved a family of problems with a comparison and a subtraction.
The [Lean quota proof](../lean/Shikaku/Quota.lean) connects the VM check
to the mathematical sum. The [arithmetic guide](ARITHMETIC.md#three-comparisons-suffice)
shows why the subtraction works even when the sum would overflow a word.

Now consider [compilation itself](WITNESSES.md#can-a-checker-produce-a-compiler).
Given one expression, find an instruction list that works for every
admitted input. Given the rules for translating expressions, find a
compiler that produces such a list for every expression. **The same
idea applies twice.**

### State the mathematics before choosing a representation

In the [narrow quota](ARITHMETIC.md#narrow-inputs), the first two
fields hold four-bit values. Both `15 + 1` and `16 + 0` equal 16.
Only the first pair fits the fields. A width constrains an input.
The sum can still need another bit. This distinction lets the
[backends](BACKENDS.md#a-backend-is-a-second-interpreter) use different
arithmetic to answer the same question.

### Prefer language features that admit constructive solutions

Some rules tell us how to build an answer. Others leave us with a
search. When two designs express the same check, prefer the one that
helps the compiler derive a direct procedure.

Suppose the service also requires transfers in multiples of four bytes.
If we kept the interval from 0 through 10, we can immediately choose
8 as the largest transfer. If we kept only 10, the new check rejects
our one candidate.
**Keep the choices open until the requirements are known.** Sometimes
the most useful thing a rule gives us is a bound.

The same question comes up in [block production](WITNESSES.md#state-transitions).
Consensus rules might admit an empty block. If the producer should
include as many eligible transactions as possible, say so separately.

Construction is a [design preference](WITNESSES.md#evaluating-a-language-feature).
A useful check can stand on its own. A failed search can leave the
question open. A claim that no solution exists needs its own evidence.

### Let search do the hard work

**Keep witnesses cheap to check. Make claims of optimality independently
verifiable.**

A compiler changes the order in which it evaluates a graph of
expressions and cuts the peak from four live values to three. Each
node runs once. A result can reuse an input's slot at its last use.
We can check the proposed order without trying any others. Walk it
once to check that each input is ready and record its last use. Walk
it again to count how many results must stay live after each step.

**Three slots suffice. Are three necessary?** The order answers the
first question. For the second, ask whether *any* legal order for the
same graph can fit in two slots under the same rules for reusing
storage. A [SAT solver](SAT.md) can supply a proof that we can check
independently. If the search runs out of time, we still have a useful
[improvement](WITNESSES.md#how-should-we-order-witnesses). Whether
we can do better remains open.

### An implementation can be optional even when its correctness specification is mandatory.

Unplug the optimizer. Which promises can we still keep?

In the [scheduling experiment](EXTENSIONS.md#can-a-scheduler-change-the-answer),
the compiler can use the original order if the solver is absent or
proposes reading a value before it exists. We can prove that every
order the checker accepts gives the same decision on the same inputs.
That proof survives replacing the solver or removing it entirely.

Now promise the caller that three slots suffice. The original order
needs four. We must find another checked order that fits or report
that we cannot supply one. The [fallback](BOOTSTRAPPING.md#can-we-build-without-the-optimizer)
owes the caller the same guarantee.

## Smart compiler, deliberately simple VM

Lean can delegate search to an offline solver. When we can solve a
problem ahead of time, send the host a direct procedure. When the hard
work depends on fresh facts, keep it in the producer and supply the
candidate to the ordinary Boolean check. Hiding an expensive search
inside one opcode would still make every evaluator pay for it.

### Extend the language before extending the VM

Shikaku has [Rust-like syntax and declarative semantics](TUTORIAL.md#read-a-predicate-like-a-rust-function).
The [lease policy](../examples/lease.shk) uses a type parameter to keep
leases for jobs and windows apart. The compiler checks the types, then
emits two deadline loads and a comparison. The VM needs no concept of
a lease, a job, or a type parameter.

Sometimes an instruction earns its place. The [quota comparison](ARITHMETIC.md#check-the-cost)
takes four instructions and three stack slots. An equivalent expansion
using the time window test takes nine instructions and four slots.
We can give a reason for the opcode, measure the saving, and prove
that the two decisions agree given sufficient budgets.

### Account for the work before running it

Every admitted program should terminate with a well-defined answer
within a statically established bound. The evaluator must be able to
[check that bound independently](ARITHMETIC.md#admission-before-execution).
Counting instructions alone misses the work of comparing two byte
strings. **Resource accounting is mandatory.** Whether to impose a
tighter budget is a host decision. The v0.2 VM checks the supplied
budgets and the format's own limits.

**A denial is a decision. A missing fact is an error.** With a budget of
three instructions the quota program cannot run. Raise the budget to
four but omit the limit and it still cannot run. Only with all three
inputs can the rule deny the 11-byte request. Negating the rule must
never turn either error into permission.

The same distinction explains the [fingerprint example](../examples/fingerprint.shk).
A 33-byte candidate fails to equal a 32-byte value. A 65-byte candidate
exceeds the declared 64-byte bound and prevents evaluation altogether.

## Central policy, local decisions

The goal is to [publish one rule](DEPLOYMENT.md) that different hosts
can evaluate locally. The same rule and facts should give the same
answer. A worker about to deliver a reply may have newer facts than
the gateway that accepted the request.

### Preserve meaning across the host boundary

Unix time and elapsed ticks both fit in a machine word. Swapping them
preserves every table length. [Typed bindings](THREE-WAYS.md#generate-typed-rust-bindings)
keep the clocks distinct. An [interface description](INTERFACE.md)
can tell an installer which clock a slot expects. The host still has
to read the right clock.

The host also decides [whose word to accept](TUTORIAL.md#who-decides-what-to-believe)
and performs the authorized operation. Knowing the number of a job
does not confer authority over it.

### Check the history, including what the caller learns

In the [ShellGuard model](LEAN.md#from-an-answer-to-a-reply), a retry
at tick 20 returns the original `Pending` reply. A new query at the
same tick sees `Cancelled`. At tick 40 the grant has expired and the
retry must reveal neither. **Cache the reply. Check permission again.**

**Even a veto can leak a bit.** An extra requirement can only narrow
the set of accepted requests. If it vetoes a public request whenever
a private flag is set, the caller can learn that flag. Ask separately
whether two histories that differ only in private data produce the
same observable replies.

**Which distinctions must survive?** Suppose two histories differ
only in a private upload. A reader without access to that fact
must see the same reply in both. A [superoptimizer](SUPEROPTIMIZATION.md#what-can-the-caller-observe)
asks the same question in reverse. If two inputs require different
answers, can the program still tell them apart? The same
[information ordering](https://arxiv.org/pdf/2211.10099#page=6)
bounds how much the reader may learn and how little the program
may remember.

**Denying an effect and consuming authority are independent operations.**
In the [proposed launch protocol](../README.md#where-were-headed), a
wrong token leaves the owner's approval intact. A failed final check
after commitment spends the handoff. Neither dispatches a job. The
difference appears when someone tries again.

## Write Shikaku specifications from first principles

**Give the specification a chance to disagree with the implementation.**

Shikaku looks enough like Rust that it can be tempting to translate
the function under review line by line. Suppose a Rust function
accidentally requires a grant to be revoked. Copy that condition into
Shikaku and you could prove agreement on every input while both
programs allow a revoked grant to pass.

Start with the protocol and the threats it must address. Who may do
what, on whose authority, and when? Which facts can change between
accepting a request and acting on it? Write down a case that must pass
and the smallest change that must make it fail.

In the [ShellGuard example](../examples/status.shk), a reader can lose
access while a reply waits for delivery. The request must still be
bound to the original exchange and the grant must still be unrevoked.
Those two obligations give us `live`.

```rust
predicate live(facts: Facts) {
    require facts.bound;
    require !facts.revoked;
}
```

Start with a request that meets every requirement. It must pass.
Change only `revoked` to `true`. It must fail. Testing both catches
an inverted check and also rules out a policy that always denies.
Compare the [`admit` and `revoked` cases](../rust/tests/fixtures/status.txt).
The [Lean reference rule](../lean/Shikaku/Reference.lean#L85) supplies
the expected answers. Review that rule against the protocol too.

Independent reasoning can lead to different formulas. A grant covers
the interval from `start` up to, but excluding, `start + lifetime`.
The implementation checks the start, then compares the grant's age
with its lifetime to avoid overflow. [Lean proves the two formulations
agree](../lean/Shikaku/Time.lean#L28). The protocol tells us why a
30-tick grant starting at tick 10 must work at 39 and expire at 40.

**If the Rust implementation disappeared tomorrow, could you still
justify every `require` in the Shikaku program?**

### Make the specification executable

A policy can be useful even when the application never runs the VM.
[ShellGuard uses Shikaku to check Rust code](../README.md#model-checking-rust-with-kani).
The [audit guide](AUDIT.md) separates what Lean proves about the model,
what Kani checks about a Rust implementation, and what the host must
establish at the point of use.

Whether the proposed answer is a number, a credential, a block, or
a compiled program, we should be able to hand it back to the rule
that asked the question.
