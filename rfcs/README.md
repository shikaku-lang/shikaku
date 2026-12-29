# Shikaku RFCs

A request for comments (RFC) records a design decision, the examples
that led to it, and what an implementation would have to demonstrate.
The [grammar](../docs/GRAMMAR.md) and [examples](../examples/) describe
what you can run today.

| RFC | Question | Status |
| --- | --- | --- |
| [0001](0001-unsigned-integers.md) | What does an unsigned integer's width mean? | Accepted |
| [0002](0002-byte-inputs.md) | When does a byte input's length prevent evaluation? | Accepted |
| [0003](0003-rule-derived-emission.md) | Should the emission rules also construct the instructions? | Accepted |
| [0004](0004-binary-patterns.md) | How can a pattern bind typed fields and byte ranges from one input? | Accepted |

## When to write one

Use an RFC when reasonable implementations could disagree about what
a program means. Examples include changes to typing, authorization
decisions, input contracts, bytecode, resource bounds, or what the host
must trust. Bring a small example that exposes the disagreement.

Fixes that restore documented behavior, new examples, refactoring, and
most tooling changes can go straight to a normal PR. Existing design
notes in [docs](../docs/README.md) need no retroactive RFCs.

## From question to decision

1. Copy [the template](0000-template.md) to `rfcs/0000-short-name.md`
   and open a PR. Start the conversation with a program, its expected
   result, and a specific question for reviewers. Add the PR link to
   the draft. One decision per RFC; an implementation can follow later.
2. Review the design on the PR. Try to find two plausible answers for
   the same facts. Record counterexamples, alternatives, and reasons
   for changing the proposal in the RFC itself.
3. When the design is ready, a maintainer posts a proposed disposition
   (accept, postpone, or decline), the reasons, and a date at least
   seven calendar days away for final comments. Address substantive
   objections before deciding. Restart that window if the design changes
   materially. Silence does not accept an RFC.
4. A maintainer records the decision and rationale on the PR. For
   acceptance, assign the next unused four-digit number, rename the
   file, mark it **Accepted**, update this index, and merge. Reserve
   `0001` for the pilot. Numbers are independent of PRs and releases.
   For postponement or rejection, close without merging and say what
   evidence or change would justify reopening.

## After acceptance

Acceptance settles the design. It does not ship the feature, freeze
the VM, or promise a release. Link a tracking issue from the RFC. Use
it to track implementation, proofs, tests, documentation, and any
release decision. Link implementation PRs back to the RFC.

Correct errors in place. For a different decision, write a new RFC,
link the two, and mark the old one **Superseded** in the file and index
when the replacement is accepted. Keep the original rationale readable.

Adapted from the [Rust RFC process](https://github.com/rust-lang/rfcs#what-the-process-is)
and [template](https://github.com/rust-lang/rfcs/blob/main/0000-template.md).
After the pilot, review whether the examples, review period, and tracking
issue were worth the work before adding more process.
