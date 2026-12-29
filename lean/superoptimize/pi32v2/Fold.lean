import Pi32v2.Proofs

/-!
# Combining two arithmetic right shifts

Consider two scalar ASRs where the second reads and overwrites the
first destination. One ASR can produce the same registers and flags
by shifting the original input by the sum of the two counts, capped
at 32. The cap matters for carry as well as for the result. A shift
by 31 already fills the word with its sign, but carry still comes
from bit 30. A shift by 32 copies the sign into carry too.
-/

namespace Superoptimize

open Pi32v2

/-- Number bits from 0 at the least significant end. After shifting
the word `x` right by `n`, output bit `i` reads input bit `n + i`.
Arithmetic sign extension makes every index above 31 read bit 31. -/
private theorem shift_bit (x : Word) (n i : Nat) (hi : i < 32) :
    (x.sshiftRight n).getLsbD i = x.getLsbD (min (n + i) 31) := by
  -- The index i is in range for the result. Only the source index
  -- can cross the boundary between the original bits and sign fill.
  rw [BitVec.getLsbD_sshiftRight]
  simp only [decide_eq_false (Nat.not_le.mpr hi), Bool.not_false, Bool.true_and]
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega), BitVec.msb_eq_getLsbD_last]

/-- Trace result bit i through shifts by a and then b. If b + i
already selects sign fill, adding a still selects sign fill. Otherwise
the original index is a + b + i, again capped at 31. Capping the
combined shift at 32 therefore preserves every result bit. -/
private theorem shift_twice (x : Word) (a b : Nat) :
    (x.sshiftRight a).sshiftRight b = x.sshiftRight (min (a + b) 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [shift_bit _ _ _ hi, shift_bit _ _ _ (by omega), shift_bit _ _ _ hi]
  congr 1
  omega

/-- The second ASR sets carry to bit b - 1 of the intermediate
word. Its effective count b is in 1..32, so this bit always exists.
Its index in the original word is min(a + b - 1, 31), exactly one
less than the combined effective count min(a + b, 32). -/
private theorem carry (x : Word) (a b : Nat) (hb : 1 ≤ b ∧ b ≤ 32) :
    (x.sshiftRight a).getLsbD (b - 1) = x.getLsbD (min (a + b) 32 - 1) := by
  rw [shift_bit _ _ _ (by omega)]
  congr 1
  omega

/-- Replacing ASRs `a` and `b` with `c` preserves every register and
all four flags. The original source may equal the destination. Each
instruction reads its operands before writing its result. -/
theorem fold_correct (a b c : Asr) (link : b.src = a.dst) (overwrite : b.dst = a.dst)
    (input : c.src = a.src) (output : c.dst = a.dst)
    (count : c.amount = min (a.amount + b.amount) 32) (s : State) :
    (exec b (exec a s)).reg = (exec c s).reg ∧
    (exec b (exec a s)).flags = (exec c s).flags := by
  -- Both sequences compute N and Z from the same result and preserve
  -- the incoming V. The carry identity accounts for the last bit lost.
  simp only [exec, Asr.source, Asr.dest, link, overwrite, input, output,
    count, ite_true, shift_twice, carry _ _ _ b.amount_bounds, and_true]

  -- At the shared destination the second write hides the first.
  -- All other registers keep their initial values.
  funext r
  by_cases h : r = a.dest <;> simp [Asr.dest] at h <;> simp [h]

/-- Rust observes the signed value, with no carry output. For the
Rust expression we can stop at 31, the largest legal i32 shift. At
every result bit, both 31 and 32 select the original sign bit. -/
theorem rust_value (x : Word) (a b n : Nat) (chosen : n = min (a + b) 32) :
    (x.sshiftRight a).sshiftRight b = x.sshiftRight (min n 31) := by
  rw [shift_twice, chosen]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [shift_bit _ _ _ hi, shift_bit _ _ _ hi]
  congr 1
  omega

end Superoptimize
