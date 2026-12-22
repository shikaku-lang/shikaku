# Shikaku documentation

Read the [ShellGuard policy](../examples/status.shk), then
[run it](../README.md#run-the-policy) to see how revocation and
expiration affect access to a cached reply.

## The current language

- [Types](TYPES.md) follows a comparison from a field name to an opcode.
  Try changing a job ID to a window ID to see what the compiler catches.
- [Grammar](GRAMMAR.md) specifies both Shikaku v0.1 source syntaxes
  (`.shk`), SHK v1 bytecode (`.shkc`), and the limits on execution.
- [Design](DESIGN.md) maps the ShellGuard inputs to slots and identifies
  the theorem, test, or caller obligation behind each claim.
- [Audit](AUDIT.md) shows how to inspect the Lean statements, replay
  the proofs, and check them with a second implementation.

## Background and proposals

- [Influences](INFLUENCES.md) starts with Martín Abadi on whose word
  a service should accept, and for what purpose.
- [Parameterized data and predicates](TYPES.md#proposal-parameterized-data-and-predicates)
  considers a shared schema language for Proofbuf and Shikaku.
- [Modes](MODES.md) works through two ways to run one credential rule:
  checking a macaroon and issuing one. Both this and the generics
  proposal are design sketches.

For maintenance, see the [build and test commands](../AGENTS.md#checks)
and the [Rust release process](RELEASING.md).
