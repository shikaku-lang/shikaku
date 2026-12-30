import Shikaku.Preparation

/-!
# Which shift triples does the scalar checker accept?

The [Rust binding](../../rust/superoptimize-core/src/checker.rs) accepts
nine full-width words. Its decision must agree with the finite VM even
on inputs a decoder would never produce. For example, adding two counts
can require 65 bits. The VM compares the exact sum in `Nat`.

The [instruction proof](pi32v2/Shift.lean) supplies the extra bounds
that turn an accepted triple into a valid replacement.
-/

set_option autoImplicit false

namespace Superoptimize
open Shikaku

/-- The typed tree for [asr.shk](../../superoptimize/pi32v2/asr.shk).
[Check.lean](Check.lean) compares both compilations byte for byte.
The first four tests fix the data flow. The last accepts the exact
sum or a full word of sign fill when the sum reaches 32. -/
def rule : Shikaku.Expr .flag :=
  .and (.eqWord (.word 3) (.word 1))
  (.and (.eqWord (.word 4) (.word 1))
  (.and (.eqWord (.word 6) (.word 0))
  (.and (.eqWord (.word 7) (.word 1))
  (.or (.sumCmp .eq (.word 2) (.word 5) (.word 8))
       (.and (.eqWord (.word 8) (.lit 32))
             (.not (.sumCmp .lt (.word 2) (.word 5) (.lit 32))))))))

namespace ShiftRule

/-- Keep the two original shifts and the proposed replacement in
entry order. Each contributes its source, destination, and count. -/
def facts (aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount : UInt64) : FiniteFacts where
  words := [aSrc, aDst, aCount, bSrc, bDst, bCount, cSrc, cDst, cCount]

def program := serialize (compile rule)

def run (aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount : UInt64) : Option Bool :=
  executeFinite (facts aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount) program 30

/-- Thirty steps suffice for every input. Without a decoder guarantee
that cCount is at most 32, the exact-sum case can also accept larger
counts. Keep both disjuncts in the statement. -/
theorem decision (aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount : UInt64) :
    run aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount =
      some (decide (bSrc.toNat = aDst.toNat) &&
        (decide (bDst.toNat = aDst.toNat) &&
        (decide (cSrc.toNat = aSrc.toNat) &&
        (decide (cDst.toNat = aDst.toNat) &&
        (decide (aCount.toNat + bCount.toNat = cCount.toNat) ||
         (decide (cCount.toNat = 32) && !decide (aCount.toNat + bCount.toNat < 32))))))) := by
  -- The nine slots cover every load. Transfer the result to the
  -- expression evaluator, where the constant indices reduce directly.
  have covered : (facts aSrc aDst aCount bSrc bDst bCount cSrc cDst cCount).covers
      (requiredInputs (compile rule)) = true := by rfl
  rw [run, program, executeFinite_eq _ _ _ _ (roundtrip (compile rule)), ite_eq_left covered,
    bytecode_correct _ rule _ _ rfl (by decide)]
  rfl

end ShiftRule
end Superoptimize
