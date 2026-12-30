import Abs
import pi32v2.Fold
import ShiftRule
import Shikaku.ByteFrontend
import Shikaku.Wire

/-!
# Can the checker supply an instruction?

Fix two decoded arithmetic right shifts, a and b. Which instruction c
can replace both for every input? The answer depends on what the next
instruction can observe. A caller might read the register, branch on
carry, or do both. Check c with Shikaku, then use the ISA semantics to
prove what accepting means. The search needs no sample inputs.
-/

namespace Superoptimize
open Pi32v2

/-- Derive all nine words from instructions. The decoder supplies
the register and count bounds, so an arbitrary table is not a witness. -/
def facts (a b c : Asr) : Shikaku.Facts where
  words
    | 0 => a.src.val | 1 => a.dst.val | 2 => a.amount
    | 3 => b.src.val | 4 => b.dst.val | 5 => b.amount
    | 6 => c.src.val | 7 => c.dst.val | 8 => c.amount
    | _ => 0
  flags := fun _ => false
  ids := fun _ => ⟨List.replicate 16 0, by simp⟩

def accepts (a b c : Asr) : Bool := rule.eval (facts a b c)

/-- The exact sum cannot exceed 32 if it equals a decoded count.
Conversely, when the sum exceeds 32 only the sign-fill clause can pass. -/
theorem accepts_iff (a b c : Asr) :
    accepts a b c = true ↔ b.src = a.dst ∧ b.dst = a.dst ∧
      c.src = a.src ∧ c.dst = a.dst ∧ c.amount = min (a.amount + b.amount) 32 := by
  simp [accepts, rule, Shikaku.Expr.eval, Shikaku.SumCmp.test, facts, Fin.ext_iff]
  have := c.amount_bounds
  intro _ _ _ _
  change (a.amount + b.amount = c.amount ∨ c.amount = 32 ∧ 32 ≤ a.amount + b.amount) ↔ _
  omega

/-- The assembled Shikaku decision takes 30 VM instructions. The cost
of checking one candidate is distinct from its pi32v2 execution cost. -/
theorem vm (a b c : Asr) :
    Shikaku.execute (facts a b c) (Shikaku.serialize (Shikaku.compile rule)) 30 =
      some (accepts a b c) :=
  Shikaku.bytecode_correct _ rule _ _ rfl (by decide)

/-- The rule fixes both registers. Search just the 32 encoded count
fields, including field zero. No arithmetic recipe for the answer is
needed by the search. Return none when the rule has no witness. -/
def synthesize (a b : Asr) : Option Asr :=
  ((List.finRange 32).map (fun n => Asr.mk a.dst a.src n)).find? (accepts a b)

/-- Searching only these registers cannot lose an accepted witness. -/
theorem complete (a b c : Asr) (ok : accepts a b c = true) :
    ∃ w, synthesize a b = some w := by
  obtain ⟨_, _, input, output, _⟩ := (accepts_iff a b c).mp ok
  cases found : synthesize a b with
  | some w => exact ⟨w, rfl⟩
  | none =>
    -- The enumerator visits c. A miss says every visited entry failed.
    have mem : c ∈ (List.finRange 32).map (fun n => Asr.mk a.dst a.src n) :=
      List.mem_map.mpr ⟨c.imm, List.mem_finRange _, by rw [← input, ← output]⟩
    exact False.elim (List.find?_eq_none.mp found c mem ok)

/-- Every pair with the required data flow has a witness. Use the
closed form only to prove existence, independently of the scan. -/
theorem feasible (a b : Asr) (link : b.src = a.dst) (overwrite : b.dst = a.dst) :
    ∃ w, synthesize a b = some w := by
  -- Counts 1 through 31 fit the field. Any larger sum selects zero.
  let n := a.amount + b.amount
  let field : Fin 32 := if h : n < 32 then ⟨n, h⟩ else 0
  apply complete a b ⟨a.dst, a.src, field⟩
  refine (accepts_iff ..).mpr ⟨link, overwrite, rfl, rfl, ?_⟩
  have := a.amount_bounds
  change (if field.val = 0 then 32 else field.val) = min n 32
  have hn : 1 ≤ n := by unfold n; omega
  unfold field
  split
  · simp [Nat.ne_of_gt hn]; omega
  · simp; omega

/-- Compare straight-line programs at their respective exits. All
registers and all four flags are visible. No observation is made between
the two instructions. The fetch theorem below accounts for PC and memory. -/
def run (p : List Asr) (s : State) : State := p.foldl (fun t i => exec i t) s

def Equivalent (p q : List Asr) : Prop :=
  ∀ s, (run p s).reg = (run q s).reg ∧ (run p s).flags = (run q s).flags

/-- A rewrite can preserve every returned word and still change a branch.
After shifting by 31, every bit equals the sign bit. One further shift
leaves that word intact but replaces bit 30 in carry with bit 31. -/
theorem carry_matters :
    (∀ x : Word, (x.sshiftRight 31).sshiftRight 1 = x.sshiftRight 31) ∧
    ¬Equivalent [⟨0, 0, 31⟩, ⟨0, 0, 1⟩] [⟨0, 0, 31⟩] := by
  refine ⟨fun x => rust_value x 31 1 32 rfl, ?_⟩
  -- Set bit 30 and clear the sign bit. Both programs return zero in
  -- r0. Only the single shift leaves carry set.
  intro same
  let s : State := ⟨fun _ => 0x40000000, fun _ => 0, ⟨false, false, false, false⟩, 0⟩
  have h := congrArg Flags.c (same s).2
  simp [run, exec, s, Asr.amount, Asr.source, Asr.dest] at h
  revert h
  decide +kernel

/-- Every accepted replacement preserves the two observable tables
for every starting state, even if a different search proposed it. -/
theorem sound (a b c : Asr) (ok : accepts a b c = true) : Equivalent [a, b] [c] := by
  obtain ⟨link, overwrite, input, output, count⟩ := (accepts_iff a b c).mp ok
  exact fold_correct a b c link overwrite input output count

namespace ShiftRule

/-- Supply the nine arguments of `OptimizerProof.replaces` once. We can
inspect the table with `facts` or evaluate the same arguments with `run`.
Field zero contributes an effective shift of 32. -/
def withDecoded {α : Type} (a b c : Asr)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt64 → UInt64 → UInt64 → α) : α :=
  k a.src.val.toUInt64 a.dst.val.toUInt64 a.amount.toUInt64
    b.src.val.toUInt64 b.dst.val.toUInt64 b.amount.toUInt64
    c.src.val.toUInt64 c.dst.val.toUInt64 c.amount.toUInt64

/-- The finite VM must read the same nine words as the ISA specification,
in order. Swapping the counts in slots 2 and 5 preserves their sum and
every decision, so comparing the answers alone cannot check this. -/
theorem bindings (a b c : Asr) :
    (withDecoded a b c facts).words.map UInt64.toNat =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List UInt8).map (Superoptimize.facts a b c).words := by
  -- Each register number fits in three bits. The effective count
  -- ranges from 1 to 32. Both survive the trip through a VM word.
  have reg (r : Fin 8) : r.val.toUInt64.toNat = r.val := by simp; omega
  have count (i : Asr) : i.amount.toUInt64.toNat = i.amount := by
    have := i.amount_bounds
    simp
    omega

  -- Compare the packed list with the independent slot lookup above.
  simp only [withDecoded, facts, List.map_cons, List.map_nil, reg, count]
  rfl

/-- Evaluate the very arguments whose positions `bindings` checks. -/
def runDecoded (a b c : Asr) : Option Bool := withDecoded a b c run

/-- For every decoded triple, the finite VM returns the instruction
checker's answer, including when it rejects the proposed rewrite. -/
theorem run_eq_accepts (a b c : Asr) :
    runDecoded a b c = some (accepts a b c) := by
  -- Use the equality for each slot in the finite decision. What
  -- remains is the original rule evaluated on the decoded facts.
  have h := bindings a b c
  simp only [withDecoded, facts, List.map_cons, List.map_nil, List.cons.injEq] at h
  obtain ⟨aSrc, aDst, aCount, bSrc, bDst, bCount, cSrc, cDst, cCount, _⟩ := h
  rw [runDecoded, withDecoded, decision, aSrc, aDst, aCount, bSrc, bDst, bCount,
    cSrc, cDst, cCount]
  rfl

/-- A successful check on these nine words preserves all registers
and flags at exit for every initial state. An arbitrary word table
could claim an exact sum of 33, which no decoded shift can have. -/
theorem run_sound (a b c : Asr) (ok : runDecoded a b c = some true) :
    Equivalent [a, b] [c] := by
  rw [run_eq_accepts] at ok
  exact sound a b c (Option.some.inj ok)

end ShiftRule

/-- One instruction is least among *all* equivalent ASR lists. Each
costs two bytes, so this also proves minimum size. Empty code leaves
Z alone. A shift sees the zero input and sets Z, separating the two
programs even when their register tables agree on that input. -/
theorem minimum (a b c : Asr) (ok : accepts a b c = true) :
    Equivalent [a, b] [c] ∧
    ∀ p, Equivalent [a, b] p → [c].length ≤ p.length ∧ 2 * [c].length ≤ 2 * p.length := by
  have eq := sound a b c ok
  refine ⟨eq, ?_⟩
  intro p same
  cases p with
  | cons x xs => simp <;> omega
  | nil =>
    let s : State := ⟨fun _ => 0, fun _ => 0, ⟨false, false, false, false⟩, 0⟩
    have hz := congrArg Flags.z ((eq s).2.symm.trans (same s).2)
    simp [run, exec, s] at hz

/-- Run the old and new images at their own even instruction boundaries.
Their code bytes can differ, so each must preserve its own memory. The
caller maps the two fall-through addresses and rules out observations
of the removed instruction boundary, including jumps into the pair. -/
theorem fetched (a b c : Asr) (ok : accepts a b c = true) (s t : State)
    (regs : s.reg = t.reg) (flags : s.flags = t.flags)
    (evenS : s.pc.toNat % 2 = 0) (evenT : t.pc.toNat % 2 = 0)
    (first : (s.mem s.pc, s.mem (s.pc + 1)) = encode a)
    (second : (s.mem (s.pc + 2), s.mem (s.pc + 2 + 1)) = encode b)
    (new : (t.mem t.pc, t.mem (t.pc + 1)) = encode c) :
    ∃ u v, (step s).bind step = some u ∧ step t = some v ∧
      u.reg = v.reg ∧ u.flags = v.flags ∧ u.mem = s.mem ∧ v.mem = t.mem ∧
      u.pc = s.pc + 4 ∧ v.pc = t.pc + 2 := by
  -- Adding two preserves alignment, even if the 32-bit PC wraps.
  have evenB : (exec a s).pc.toNat % 2 = 0 := by
    change (s.pc + 2).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change ((s.pc.toNat + 2) % 2^32) % 2 = 0
    omega
  refine ⟨exec b (exec a s), exec c t, ?_, step_encoded t c evenT new,
    ?_, ?_, rfl, rfl, ?_, rfl⟩
  · rw [step_encoded s a evenS first]
    exact step_encoded (exec a s) b evenB second
  -- The shift reads only registers and flags. Different instruction
  -- addresses and bytes cannot affect either of these outputs.
  · exact (sound a b c ok s).1.trans (by change (exec c s).reg = _; simp [exec, regs])
  · exact (sound a b c ok s).2.trans (by change (exec c s).flags = _; simp [exec, regs, flags])
  · change s.pc + 2 + 2 = s.pc + 4
    rw [BitVec.add_assoc]
    rfl

/-- The scan returns only accepted candidates. The lower bound above
therefore applies even to instructions outside the scanned register pair. -/
theorem optimal (a b c : Asr) (found : synthesize a b = some c) :
    Equivalent [a, b] [c] ∧
    ∀ p, Equivalent [a, b] p → [c].length ≤ p.length ∧ 2 * [c].length ≤ 2 * p.length :=
  minimum a b c (List.find?_some found)

/-- Link an accepted instruction to the value-only Rust lowering. Even
when a sum of 32 selects field zero, Rust never has to shift by 32. -/
theorem result (a b c : Asr) (ok : accepts a b c = true) (x : Word) :
    (x.sshiftRight a.amount).sshiftRight b.amount = x.sshiftRight (min c.amount 31) :=
  rust_value _ _ _ _ ((accepts_iff a b c).mp ok).2.2.2.2

end Superoptimize

namespace Superoptimize.Raw
open Pi32v2
open Shikaku

/-- In memory order each low byte is 1sss1ddd and each high byte
is 101nnnnn. The entry takes the pair in one slot and the candidate
in the other, so the host supplies neither tags nor scalar facts. -/
def bytes (i : Asr) : List UInt8 :=
  [UInt8.ofBitVec (Pi32v2.encode i).1, UInt8.ofBitVec (Pi32v2.encode i).2]

def input (a b c : Asr) : Bytes.Table := [bytes a ++ bytes b, bytes c]

def fields (s d n : UInt8) : List Pattern.Field :=
  [.literal 1 1, .bind 3 s, .literal 1 1, .bind 3 d, .literal 3 5, .bind 5 n]

def layouts : List Pattern.Split :=
  [⟨0, fields 255 254 253, .bind 255, []⟩,
   ⟨255, fields 252 251 250, .exact, []⟩,
   ⟨1, fields 249 248 247, .exact, []⟩]

/-- Each new binding goes at the head of the capture list. The
only view is the two-byte suffix after the first original shift. -/
def captured (a b c : Asr) : Pattern.Captures where
  views := [(255, bytes b)]
  words :=
    [(247, c.imm.val.toUInt64), (248, c.dst.val.toUInt64), (249, c.src.val.toUInt64),
     (250, b.imm.val.toUInt64), (251, b.dst.val.toUInt64), (252, b.src.val.toUInt64),
     (253, a.imm.val.toUInt64), (254, a.dst.val.toUInt64), (255, a.src.val.toUInt64)]

/-- The bindings in [asr-bytes.shk](../../../superoptimize/pi32v2/asr-bytes.shk)
are allocated downwards from 255. Counts 253, 250, and 247 are raw
five-bit fields. Zero means a full-width shift. -/
def body : Expr .flag :=
  let zero := fun i => Expr.eqWord (.word i) (.lit 0)
  let sum := fun op rhs => Expr.sumCmp op (.word 253) (.word 250) rhs
  .and (.eqWord (.word 252) (.word 254))
  (.and (.eqWord (.word 251) (.word 254))
  (.and (.eqWord (.word 249) (.word 255))
  (.and (.eqWord (.word 248) (.word 251))
  (.and (.or (.not (zero 253)) (zero 247))
  (.and (.or (.not (zero 250)) (zero 247))
  (.and (.or (sum .eq (.word 247)) (zero 247))
        (.or (.not (zero 247))
             (.or (zero 253) (.or (zero 250) (.not (sum .lt (.lit 32))))))))))))

def program : Bytes.Program :=
  ⟨[(0, .exact 4), (1, .exact 2)], (compile body).map Bytes.Instr.scalar⟩

/-- On the nine encoded fields, the binary rule makes exactly the
decision of the decoded rule. Every field fits in a word. The first
two requirements also let us substitute the temporary for the second
destination in the output comparison. -/
theorem accepts_iff (a b c : Asr) :
    body.eval ((captured a b c).facts {}).total = true ↔ Superoptimize.accepts a b c = true := by
  rw [Pattern.Captures.total, Superoptimize.accepts_iff]
  simp [body, Expr.eval, SumCmp.test, captured, List.lookup, Fin.ext_iff]
  have reg (i : Fin 8) : i.val % 2 ^ 64 = i.val := Nat.mod_eq_of_lt (by omega)
  have imm (i : Fin 32) : i.val % 2 ^ 64 = i.val := Nat.mod_eq_of_lt (by omega)
  simp only [reg, imm, Asr.amount]
  refine and_congr_right fun _ => and_congr_right fun dst => and_congr_right fun _ => ?_
  rw [dst]
  refine and_congr_right fun _ => ?_
  -- Separate the reserved encoding for 32 in each field. When none
  -- is zero, the sum must be exact and must fit in five bits.
  by_cases za : a.imm.val = 0 <;> by_cases zb : b.imm.val = 0 <;> by_cases zc : c.imm.val = 0 <;>
    simp [za, zb, zc] <;> omega

/-- Minimum instruction count and size follow for the raw field check
using the same model of registers, flags, and competing ASR lists. -/
theorem minimum (a b c : Asr) (ok : body.eval ((captured a b c).facts {}).total = true) :
    Equivalent [a, b] [c] ∧
    ∀ p, Equivalent [a, b] p → [c].length ≤ p.length ∧ 2 * [c].length ≤ 2 * p.length :=
  Superoptimize.minimum a b c ((accepts_iff a b c).mp ok)

end Superoptimize.Raw
