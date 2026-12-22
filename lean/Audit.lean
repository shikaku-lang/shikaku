import Lean
import Shikaku

/-! Show the statements and exact assumptions before auditing every imported
project declaration. Keep this outside the library so it can inspect the
complete set of declarations emitted by the build. -/

#check Shikaku.validAt64_eq
#check Shikaku.bytecode_correct
#check Shikaku.compileSource_correct
#check Shikaku.Surface.conjoin_iff
#check Shikaku.validation_iff
#check Shikaku.specialize_correct
#check Shikaku.Status.specialized
#check Shikaku.Status.specialized_iff
#check Shikaku.Grant.decision_iff
#check Shikaku.Status.decision_iff
#check Shikaku.Status.refines
#check Shikaku.Status.noninterference
#check Shikaku.Status.history_noninterference
#print axioms Shikaku.validAt64_eq
#print axioms Shikaku.bytecode_correct
#print axioms Shikaku.compileSource_correct
#print axioms Shikaku.Surface.conjoin_iff
#print axioms Shikaku.validation_iff
#print axioms Shikaku.specialize_correct
#print axioms Shikaku.Status.specialized
#print axioms Shikaku.Status.specialized_iff
#print axioms Shikaku.Grant.decision_iff
#print axioms Shikaku.Status.decision_iff
#print axioms Shikaku.Status.refines
#print axioms Shikaku.Status.noninterference
#print axioms Shikaku.Status.history_noninterference

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Shikaku).isPrefixOf mod then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl} depends on disallowed axiom {ax}"
        count := count + 1
  if count == 0 then throwError "no project declarations found"
  logInfo m!"Audited {count} declarations"
