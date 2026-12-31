# Immediate arithmetic shifts on pi32v2

An arithmetic right shift moves the bits of a signed integer to the
right and fills the vacated positions with copies of the sign bit.
An *immediate* shift encodes the count in the instruction itself.

## When can we combine two shifts?

If both instructions shift the same register, we can try adding their
counts. We also need to preserve the flags that later instructions
can read. On pi32v2, carry records the last bit shifted out. Two
counts can give the same register value and different carry bits.

## Replace a pair of shifts

In the [fixed-point example](../../../rust/superoptimize/), shift
register `r0` right by 15 bits and then by 8. Leave the replacement
blank. Run the commands from `lean/superoptimize/` with the Lean toolchain used by
[Shikaku](../../lean-toolchain).

```sh
lake build
lake env lean --run Check.lean 88 af 88 a8
```

The answer is `88 b7`, an arithmetic right shift by 23. Each pair of
hexadecimal bytes is one instruction in memory order. Append two bytes
to check a proposed replacement directly.

```sh
lake env lean --run Check.lean 88 af 88 a8 88 b7
```

## What must the replacement preserve?

For shifts, [`OptimizerProof.replaces`](../../../tests/aeneas/OptimizerProof.lean)
gives us a result for nine words. What does `true` tell us about
instructions? Consider shifting by 31 bits and then by two more.
The predicate accepts both 33 (the exact sum) and 32 (sign fill).
Only 32 has an encoding, with a five-bit field of zero.

[`ShiftRule.bindings`](Shift.lean) checks every slot against the
instruction model. The first two counts must appear in slots 2 and 5
in that order. Swapping 31 and 2 preserves every decision because the
rule uses only their sum. Checking the slots catches the swap.

`ShiftRule.runDecoded` passes those same nine words to the finite VM.
`run_eq_accepts` proves that it returns the decoded checker's answer
for every triple. By `run_sound`, a true result means the replacement
preserves every register and flag at exit for every initial state.
The host still has to supply the fields of the instructions it rewrites.

Try shifting by 31 and then by one. The first shift already fills
the word with copies of the sign bit. Why keep the final shift?

```sh
lake env lean --run Check.lean 88 bf 88 a1
```

The answer is `88 a0`. The five-bit count field zero encodes a shift by
32. The [`carry_matters` theorem](Shift.lean) shows why the
checker rejects `88 bf` even though it gives the right word for every
input. Start with `r0 = 0x4000_0000`. Carry records the last bit lost.

| Program | Final r0 | Carry | Bit copied to carry |
| --- | ---: | ---: | --- |
| Shift by 31, then by 1 | 0 | 0 | Original bit 31 |
| Shift by 31 | 0 | 1 | Original bit 30 |
| Shift by 32 | 0 | 0 | Original bit 31 |

A later instruction can branch on the difference. The corresponding
Rust function exposes only the word, so a shift by 31 suffices there.

## What does the checker know?

1. The [pi32v2 model](https://github.com/fm1-rust/pi32v2-lean) decodes
   each instruction into its source, destination, and effective shift
   count. [Check.lean](../Check.lean) rejects other opcodes. Only the
   decoder or the bounded builder should populate the nine input words.
2. [The rule](../../../superoptimize/pi32v2/asr.shk) requires the second instruction
   to read and overwrite the first destination. Keeping a second live
   destination would make the first register write observable at exit.
   The replacement reads the original source and writes that destination.
3. [The builder](Shift.lean) tries the 32 count fields. The
   `complete` theorem shows that fixing both registers cannot miss an
   accepted witness. The `feasible` theorem guarantees one for every pair
   with this data flow. The `vm` theorem connects each decision to the
   Shikaku bytecode interpreter with a budget of 30 instructions.
4. [Fold.lean](Fold.lean) traces each result bit and the last bit shifted
   out. The `fetched` theorem compares every register and flag after two
   steps versus one. Each image preserves its own memory and advances its
   program counter by four or two bytes respectively. The caller must map
   the exits and exclude jumps into, or observations inside, the pair.
5. The `optimal` theorem rules out every cheaper sequence of immediate
   arithmetic right shifts. Each costs two bytes. The only cheaper
   sequence is empty, and it cannot set the zero flag on a zero input.

The [Rust optimizer](../../../rust/superoptimize-core/src/search.rs) runs its own scan
using [generated bindings](../../../rust/superoptimize-core/src/checker.rs). It works
on logical registers before register allocation. The `result` theorem
justifies using a shift by 31 for sign fill when only the word escapes.
[The Rust test](../../../tests/superoptimize/vm.rs) compares the generated predicate with the
in-tree interpreter on all 32 x 32 x 32 count triples. It supplies the
same request as nine decoded words and as [two byte slices](../../../superoptimize/pi32v2/asr-bytes.shk)
of four and two bytes. The binary program has 82 instructions and a
budget of 18 byte reads. `Raw.accepts_iff` and `Raw.minimum` relate the
rule on extracted fields to the scalar checker and its minimum. The
recognizer, macro parser, and Rust compiler are outside that proof.
