# Generate a WebAssembly module

WebAssembly (Wasm) is a portable instruction format. If your application
already runs Wasm, you can give it a Shikaku policy as a module with
one function, `allowed`. Call that function with fresh facts each time
you need a decision.

## What goes into the module?

The generator accepts [scalar programs](DESIGN.md#scalar-programs),
which read flags, words, and identifiers. It can work out which
operations to perform and how to pass the inputs as parameters
before it knows any of their values. This is *specialization*. The
rule is fixed when we generate the module. The facts can change on
every call.

## Generate a function that checks a grant

The [grant policy](../examples/grant.shk) checks whether the current
tick falls within a grant's lifetime. The host supplies the start
tick, the lifetime in ticks, and the current tick as three consecutive
words. We should therefore see three parameters and one result.

From `lean/`, compile the policy and specialize the resulting bytecode.

```sh
lake build
lake env lean --run Main.lean compile ../examples/grant.shk ../grant.shkc
lake env lean --run Main.lean wasm ../grant.shkc .lake/grant.wasm
```

The last command prints `allowed: 0 flags (0 i32), 3 words, 0 IDs`.
The output file is a complete WebAssembly binary with no imports.
Here is the type of its only export, `allowed`, in Wasm text notation.

```wat
(type (func (param i64 i64 i64) (result i32)))
```

Pass start tick 10, lifetime 30 ticks, and current tick 39. Expect
`1` (allow). At tick 40, expect `0` (deny). No Shikaku interpreter,
Lean runtime, WASI, or linear memory is needed. The
[Wasmi driver](../tests/wasm/src/main.rs) shows a running Rust host.

The [file driver](../lean/Main.lean) accepts the same `.shkc` as
`specialize`. Both commands check the full bytecode and the 1,024
instruction budget before writing anything. An invalid program is
an error, not a constant-deny module. Check the command's exit status:
a failed conversion can leave an old file at the destination.

## Calling convention

Use the [input lengths](../lean/Shikaku/Codegen.lean) for the exact
program being compiled. The CLI reports these lengths. Rust hosts
with the same bytecode can read them from
[`Program::requirements`](../rust/src/lib.rs). A table needs one past its largest loaded
index, or zero if unused. For example, a load from `word:4` requires
five arguments even without any loads from words 0 through 3.
Unused gaps can be zero. Never substitute zero for a missing fact.

Let F, W, and I be the required numbers of flags, words, and IDs.
Pass these three groups in order, with the lowest index first in each:

| Input | Wasm parameters | Mapping |
| --- | --- | --- |
| F flags | G = ceil(F / 32) values of type i32 | Flag i is bit i % 32 of parameter floor(i / 32), counting from the least significant bit. |
| W words | W values of type i64 | Word i is parameter G + i. Preserve all 64 bits, including bit 63. |
| I identifiers | 2 x I values of type i64 | ID i starts at parameter G + W + 2 x i. Read bytes 0 through 7, then 8 through 15, each as a little-endian integer. |

[ShellGuard](../examples/status.shk) uses two flags, nine words, and
four IDs. Bits 0 and 1 of the first parameter mean bound and revoked.
The nine words occupy parameters 1 through 9. The job comparison reads
parameters 10 through 13 and the window comparison reads 14 through 17.
The caller must know this layout: the signature alone cannot distinguish
the last word from the first half of an ID.

Packing gives at most 8 + 256 + 512 = 776 parameters for any v0.2
policy. One parameter per flag could require 1,024, exceeding the
[WebAssembly JS API limit](https://webassembly.github.io/spec/js-api/#implementation-defined-limits)
of 1,000. Only referenced flag bits affect the result. The host should
set unused bits to zero and check the complete input shape before
calling. Use the [VM](THREE-WAYS.md#embed-the-vm) if the budget or
input availability can change at runtime. A host error or trap is
not a policy result. Only an exact 1 authorizes the operation.

## From a typed expression to bytes

[Specialization](../lean/Shikaku/Specialize.lean) runs the stack
manipulation ahead of time. For the grant, it recovers
`.within (.word 0) (.word 1) (.word 2)`. The [backend](../lean/Shikaku/Wasm.lean)
translates this expression to the following function body:

```wat
local.get 0
local.get 2
i64.le_u
local.get 2
local.get 0
i64.sub
local.get 1
i64.lt_u
i32.and
```

The first comparison leaves `start <= now` on the stack. Above it,
compute `now - start < lifetime` using unsigned comparison. Before the
start, subtraction can wrap: with start at the maximum word and now at
zero, the computed age is one. The lower bound is false, so the final
AND still denies. After the start, the age fits even if the endpoint
does not. [`Wasm.within_eq`](../lean/Shikaku/Wasm.lean) proves this
identity on all machine words using [`validAt64_eq`](../lean/Shikaku/Time.lean).

The [quota](../examples/quota.shk) has the same Wasm signature but a
different question: does `used + request <= limit`? With parameters
0, 1, and 2 in that order, first check `used <= limit`. If so, the
remaining allowance is exactly `limit - used`. Place the request
**below** the difference so the second comparison asks whether the
request fits, including equality:

```wat
local.get 0
local.get 2
i64.le_u
local.get 1
local.get 2
local.get 0
i64.sub
i64.le_u
i32.and
```

For 90 bytes used and a limit of 100, the second comparison accepts
10 but rejects 11. At 101 bytes used, the difference wraps to the
largest word, but the first comparison already forced the answer to
false. The same guard works for strict ordering and equality: replace
only the second `i64.le_u` with `i64.lt_u` or `i64.eq`, respectively.
To test `limit < used + request`, negate the **whole** inclusive test
with `i32.eqz` after `i32.and`. [`Wasm.sumCmp_eq`](../lean/Shikaku/Wasm.lean)
proves the guarded arithmetic for all three selectors and all triples
of machine words. It does not prove the emitted instructions.

For `contains_bits(held, requested)`, compute the common bits with
`i64.and`, load `requested` again, and compare with `i64.eq`. For
`intersects_bits(held, requested)`, compare the same common bits
with zero using `i64.ne`. With an empty request, containment is true
and intersection is false. [`Wasm.bits_eq`](../lean/Shikaku/Wasm.lean)
proves both word operations agree with the predicates on naturals.

The encoder writes the type, function, export, and code sections of a
[Core 1 binary](https://www.w3.org/TR/wasm-core-1/#binary-format).
It uses unsigned LEB128 for counts and indices, but signed LEB128 for
constants. For example, the byte `40` denotes index 64 but constant
-64. Positive constant 64 needs `c0 00`. To keep the high bit of a
`u64`, encode words at or above 2^63 as the signed value obtained by
subtracting 2^64. For example, `u64::MAX` becomes `i64.const -1` and
still compares as the largest word under `i64.lt_u`. No instruction
calls out, branches, reads memory, or mutates state.

## Check the binaries

After building and compiling the grant above, run from `lean/`:

```sh
lake env lean --run Main.lean compile ../examples/status.shk ../status.shkc
lake env lean --run Main.lean compile ../examples/quota.shk ../quota.shkc
lake env lean --run Main.lean compile ../examples/narrow.shk ../narrow.shkc
mkdir -p .lake/wasm
cp ../grant.shkc ../status.shkc ../quota.shkc ../narrow.shkc .lake/wasm/
lake env lean -DwarningAsError=true --run Main.lean wasm .lake/wasm/grant.shkc .lake/wasm/grant.wasm
lake env lean -DwarningAsError=true --run Main.lean wasm .lake/wasm/status.shkc .lake/wasm/status.wasm
lake env lean -DwarningAsError=true --run Main.lean wasm .lake/wasm/quota.shkc .lake/wasm/quota.wasm
lake env lean -DwarningAsError=true --run Main.lean wasm .lake/wasm/narrow.shkc .lake/wasm/narrow.wasm
lake env lean -DwarningAsError=true --run CheckWasm.lean
cargo +stable run --locked --manifest-path ../tests/wasm/Cargo.toml -- .lake/wasm
```

[CheckWasm.lean](../lean/CheckWasm.lean) adds quota variants, literal
and mask tests, a sparse policy with the maximum signature, and a
chain of 1,023 negations to the four modules built by the CLI.
The [Rust driver](../tests/wasm/src/main.rs) instantiates each module
with Wasmi and compares each answer with the Rust VM.

For each of `quota` (at most), `below` (strictly less), `exact`
(equal), and `over` (strictly greater), the driver widens the two
counts to `u128` before adding and checks both implementations on
[2,744 triples](../rust/tests/fixtures/quota_cases.rs). The `over255`
module fixes the request at 255 bytes. Six pairs test the two remaining
inputs, including the first sum above the word range.

The [narrow quota](ARITHMETIC.md#narrow-inputs) uses the same three
word parameters. The driver checks Wasm and the Rust VM against a
widened sum and the three input bounds. The [shared cases](../rust/tests/fixtures/narrow_cases.rs)
exhaust all 8,192 in-range triples and include 2,824 with at least one
invalid word.

The `wide` module checks six constants against independent arguments,
including both sides of the sign boundary and the largest word.
Flipping the high bit of any one argument must change the decision.
For each mask predicate, the driver checks 49 pairs of sets against
an independent count of their common bits.
The [status vectors](../rust/tests/fixtures/status.txt) also carry
answers from [the reference policy](../lean/Shikaku/Reference.lean).
These tests exercise generated files. They do not prove equivalence.

## How to prove the result

For every byte string `b` and budget `n` such that
`specialize b n = some p`, the goal is that the generated bytes
decode, validate, and instantiate without imports. On a complete
snapshot of matching facts `f` and sufficient engine resources,
invoking `allowed` must terminate without a trap, leave the store
unchanged, and return exactly one i32, 0 or 1. If its value is `r`,
then `execute f b n = some (r == 1)`. Proving only that a successful
call returns the right result would let a module that always traps pass.

1. **Relate arguments to facts.** [`requirements_iff`](../lean/Shikaku/Preparation.lean)
   covers every load in `compile p` given the table lengths in `inputs p`.
   For the actual Wasm arguments, prove extraction of each packed bit, unsigned
   interpretation of each word, and equality of two halves exactly when
   the original 16 bytes agree. No condition is needed on unused slots.
2. **Prove instruction selection.** Follow [`emit_correct`](../lean/Shikaku/Compiler.lean).
   Induct on the typed tree with an arbitrary stack prefix and remaining
   instruction suffix. Show that a word operand produces the specified
   i64 and an ID denotes its two parameter indices. A flag sequence
   preserves the prefix and pushes its evaluation as a canonical i32.
   Use `within_eq` for the eager age check, `sumCmp_eq` for the
   three sum comparisons, and `bits_eq` for both mask predicates.
   Establish typing and a step bound as well as
   equality; the Wasm count differs from the VM count.
3. **Check the module and bytes.** Prove that decoding the encoder
   recovers the intended instructions, parameter types, export, and
   section boundaries. Bound the integer encodings and their lengths;
   require complete consumption. Relate the decoder on this fragment
   to the binary grammar. A round trip with a decoder that shares an
   encoder mistake would be insufficient. Prove instantiation and
   invocation of the sole function implement the stack lemma.
4. **Compose.** [`specialize_correct`](../lean/Shikaku/Specialize.lean)
   already relates `p.eval f` to bytecode execution. For successful
   source compilation, use [`compileSource_correct`](../lean/Shikaku/Frontend.lean)
   to reach the parsed tree. For the fixed status policy,
   [`Status.specialized_iff`](../lean/Shikaku/Status.lean) connects
   the result at budget 34 to the independent authorization rule.
   For the CLI's budget of 1,024, show that both budgets recover the
   same tree by reducing the two calls on the pinned bytes. Neither path
   verifies the host's binding of facts, the engine, or the parser's
   interpretation of the author's intent.

### Which Lean library?

Start with a separate proof package. The compiler needs only the
standard library and the small instruction vocabulary above.

- [PLUM's lean-wasm](https://github.com/plum-umd/lean-wasm/tree/292f16a0e775f4cc1090315d3d3b71b974c54cff)
  has a binary decoder, a validator with a success-soundness theorem,
  and a small-step semantics. First prove validation of the actual grant
  and status bytes. Next prove the grant's execution on **symbolic**
  inputs, then generalize the instruction lemmas. A sound stepper alone
  does not guarantee that a run finishes or reaches the intended result.
  Its decoder and transcription of the specification need separate review.
- [Talos](https://github.com/cajal-technologies/talos) offers an alternative
  based on weakest preconditions. Start from the desired result and
  work backwards through the instructions. Compare proof effort on the
  same grant before adopting a dependency.
- [The intrinsically typed interpreter](https://github.com/aionescu/lean-wasm)
  illustrates how to express instruction typing in Lean types.
  [T-Brick's project](https://github.com/T-Brick/lean-wasm) and
  [Wasm.lean](https://github.com/argumentcomputer/Wasm.lean) provide
  useful binary-format comparisons. [Lean VIR](https://github.com/leanprover/lean-vir)
  solves a different problem: running Lean code through its IR
  interpreter in Wasm. Here the policy itself is the Wasm function.

## Future work: proving one execution

The proof plan above asks whether the compiler preserves the decision
for every input. A [zkVM receipt](PROVING.md) answers a different
question: did a particular program produce this public result? We can
try that experiment with generated Rust, without running Wasm in a zkVM.
For a host that wants a native function, see the
[downstream backend proposal](BACKENDS.md). It describes how to check
one generated artifact at a time.
