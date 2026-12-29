import Shikaku.PatternVM
import Shikaku.ByteCompile
import Shikaku.ByteVM
import Shikaku.Frontend

/-!
# Which format does a source file require?

An unread field in [the entry](Surface.lean) can still impose a length
check. Select the format using the checked declarations, before lowering
the predicate. For marker 02 we run the [byte verifier](ByteVM.lean)
over the serialized bytes, including the complete contract table.
[Marker 03](PatternVM.lean) additionally validates every split and
derives the contracts of local views before checking the same body.
-/

set_option autoImplicit false

namespace Shikaku

/-- Reject overlong programs before encoding. Recompute the stack and
the total comparison charge from the file exactly as a consumer would. -/
def Bytes.assemble (p : Bytes.Program) : Except String (List UInt8) :=
  if p.code.length > 1024 then .error "program exceeds 1024 instructions"
  else if p.contracts.length > 256 || !Bytes.ordered p.contracts then
    .error "expected 1 to 256 byte contracts in increasing slot order"
  else
    let bytes := p.encode
    if (Bytes.validate bytes).isSome then .ok bytes
    else .error "invalid byte program, stack exceeds 32 slots, or comparison cost overflows u64"

/-- Successful assembly implies independent validation. This theorem
does not assume that the lowering pass emitted a well-typed program. -/
theorem Bytes.assemble_valid (p : Bytes.Program) (bytes : List UInt8)
    (built : Bytes.assemble p = .ok bytes) : (Bytes.validate bytes).isSome := by
  unfold Bytes.assemble at built
  split at built
  · contradiction
  split at built
  · contradiction
  simp only at built
  split at built
  · cases built; assumption
  · contradiction

/-- Use the existing scalar assembler when there are no byte inputs.
A source with byte contracts follows the same checked path up to the
point where the scalar compiler would reject it. -/
def compileProgram (source : String) : Except String (List UInt8) := do
  if source.utf8ByteSize > 65536 then throw "source exceeds 65536 bytes"
  let scalar (e : Expr .flag) : Except String (List UInt8) :=
    match assemble e with
    | some bytes => .ok bytes
    | none => .error "program exceeds 32 stack slots or 1024 instructions"

  if Parser.isNamed source then
    let entry ← Surface.checkNamed source
    if entry.contracts.isEmpty then scalar (← entry.scalarPolicy)
    else if entry.patterns.isEmpty then Bytes.assemble (Bytes.lower entry)
    else Pattern.assemble (Bytes.lower entry) entry.patterns
  else
    let (contracts, body, splits) ← Parser.parseProgram source
    if contracts.isEmpty && splits.isEmpty then scalar (← body.scalarPolicy)
    else if splits.isEmpty then Bytes.assemble (Bytes.lowerCore contracts body)
    else Pattern.assemble (Bytes.lowerCore contracts body) splits

/-- Automatic format selection preserves every successful scalar
compilation byte for byte, including the original marker. -/
theorem compileProgram_scalar (source : String) (bytes : List UInt8)
    (built : compileSource source = .ok bytes) : compileProgram source = .ok bytes := by
  -- Successful scalar compilation gives a typed Boolean policy.
  -- Its proof also gives the exact bytes, through the same assembler.
  obtain ⟨e, parsed, _⟩ := compileSource_correct source bytes built
  have assembled : assemble e = some bytes := by
    cases h : assemble e <;>
      simp [compileSource, parsed, h, Bind.bind, Except.bind, Pure.pure, Except.pure] at built
    exact congrArg some built

  -- A successful scalar parse rules out any byte contract, even an
  -- unused one. Both grammar branches must therefore choose marker 01.
  by_cases size : source.utf8ByteSize > 65536
  · simp [parse, size, Bind.bind, Except.bind] at parsed
  by_cases named : Parser.isNamed source = true
  · cases hc : Surface.checkNamed source with
    | error msg => simp [parse, size, named, Surface.parse, hc, Bind.bind, Except.bind] at parsed
    | ok entry =>
      have empty : entry.contracts.isEmpty = true := by
        by_cases h : entry.contracts.isEmpty = true
        · exact h
        simp [parse, size, named, Surface.parse, hc, Surface.Checked.scalarPolicy,
          h, Bind.bind, Except.bind] at parsed
      simp [parse, size, named, Surface.parse, hc, Bind.bind, Except.bind] at parsed
      simp [compileProgram, size, named, hc, empty, parsed, assembled, Bind.bind, Except.bind]
  · cases hc : Parser.parseProgram source with
    | error msg => simp [parse, size, named, parseCore, hc, Bind.bind, Except.bind] at parsed
    | ok plan =>
      obtain ⟨cs, body, splits⟩ := plan
      by_cases empty : (cs.isEmpty && splits.isEmpty) = true
      · simp [parse, size, named, parseCore, hc, empty, Bind.bind, Except.bind] at parsed
        simp [compileProgram, size, named, hc, empty, parsed, assembled, Bind.bind, Except.bind]
      · simp [parse, size, named, parseCore, hc, empty, Bind.bind, Except.bind] at parsed
end Shikaku
