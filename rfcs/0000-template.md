# RFC 0000: Short title

- Feature name: `short_name`
- Start date: YYYY-MM-DD
- Status: Proposed
- RFC PR: Add the link once open.
- Tracking issue: Pending acceptance.

## Summary

What decision should we make? Show proposed named syntax early.
Label examples that are proposals or intentional errors.

## Motivation

Who needs this? Give two cases the current language handles poorly.

## Guide-level explanation

Walk through a small policy and the facts supplied by its host. Predict
the result at a boundary and show one mistake the compiler should catch.

## Reference-level explanation

Give enough rules for two implementations to agree. Cover typing,
evaluation, malformed inputs, and what can fail before execution.
What is trusted? What changes in the VM, wire format, cost, or stack
limit? Can old programs change meaning? State what stays unchanged.

### How to check the design

For a language feature, can Lean [derive a constructive solution](../docs/WITNESSES.md#evaluating-a-language-feature)
ahead of time? Show what the host fixes, what the procedure could
construct, and how a second requirement affects its choices. If the
feature is useful only for checking, explain why.

State the intended theorem and assumptions in plain language. Identify
independent test oracles, boundary cases, and affected backends. Separate
existing evidence from obligations for the implementation.

## Drawbacks

Which users, hosts, or proofs pay for the feature?

## Rationale and alternatives

What happens if we do nothing? Give a concrete tradeoff for the
strongest alternative.

## Prior art

Link the closest designs. Which decisions transfer, and which do not?

## Unresolved questions

What must reviewers settle before acceptance? Say if none remain.

## Future possibilities

Which ideas does this enable without committing us to them?
