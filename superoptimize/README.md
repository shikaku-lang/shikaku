# Shikaku programs for superoptimize

A compiler emits `88 bf` on pi32v2. Is that the instruction we wanted?
It shifts register `r0` right by 31, copying the sign bit. In a
[saturating mixer](pi32v2/mix.shk), that turns an overflow bit into
a mask. Changing just the last byte to `be` would copy a second bit
into the mask. The instruction would still decode, but the mixer could
return the wrong count.

The [bootstrapping guide](../docs/BOOTSTRAPPING.md#a-shikaku-program-can-check-another-shikaku-program)
checks a proposed translation of a time window into Shikaku bytecode.
Here we apply the same idea to native instructions. In both cases
the host must supply the intended operation independently of the
code under review.

| Question | Shikaku source | Lean proof |
| --- | --- | --- |
| Does the candidate meet the cost and disclosure limits? | [`fits`](policy.shk) | [Decision and minimum](../lean/superoptimize/Policy.lean) |
| Can one shift replace two, preserving carry? | [Decoded fields](pi32v2/asr.shk) and [instruction bytes](pi32v2/asr-bytes.shk) | [Shift search](../lean/superoptimize/pi32v2/Shift.lean) |
| Did the compiler emit the reviewed AArch64 negation? | [`negate`](aarch64/negate.shk) | [Saturating negation](../lean/superoptimize/aarch64/Negate.lean) |
| Did it emit the reviewed pi32v2 gain and mix? | [`gain`](pi32v2/gain.shk) and [`mix`](pi32v2/mix.shk) | [Scaling and addition](../lean/superoptimize/pi32v2/Arithmetic.lean) |

The [Rust macro](../rust/superoptimize/) runs `fits` on the build host
and uses a generated evaluator for the decoded shift rule. We run the
binary patterns separately against [compiler output](../tests/superoptimize/probes/).
A pattern can recognize the intended instructions even if our model of
those instructions is wrong. See [how we check the proofs](../lean/superoptimize/)
and [what remains unproved](../rust/superoptimize/#what-have-we-proved).

Keep shared predicates here. Put instruction patterns under the
architecture name and use the operation as the filename. For example,
pair `aarch64/negate.shk` with its model in `lean/superoptimize/aarch64/`.
