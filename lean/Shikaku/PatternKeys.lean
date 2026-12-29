import Shikaku.PatternVM
import Shikaku.SourceViews

/-!
# Which captured views does the decision receive?

In the [frame](../../examples/frame.shk), the first split borrows `record`
from host slot `bytes:0` and the second borrows `body` from `record`.
Validation assigns contracts to both local addresses. Recognition must
populate each address exactly once. A duplicate would make the value
of `len(body)` depend on which row a lookup found first.

We compare the lists of keys up to permutation. The checker processes
both ends before computing the remaining length. The reader captures
the middle before reading the suffix. The order is immaterial once
we know every address is fresh.

The same proof tracks lengths. At most 259 host bytes leave at most
257 after the two markers and at most 255 after the header. The actual
six-byte frame leaves four bytes and then two. Each split preserves
the bound assumed by the next split and eventually by the decision.
-/

set_option autoImplicit false

namespace Shikaku.Pattern

open BinaryPatterns

private abbrev Rows := List (UInt8 × Bytes.Contract)

/-- Track destinations and fixed lengths in the view bank. Integer bindings have
a separate address space even when a slot number coincides. -/
private def dest : Field → Rows
  | .take i n => [(i, .exact n)]
  | _ => []

/-- An ignored remainder consumes the same bytes as a named one,
but a named remainder also reserves a local address. -/
private def middle (c : Bytes.Contract) : Rest → Rows
  | .bind i => [(i, c)]
  | _ => []

/-- Collect rows in the order in which they appear in a single checked
split. Prepending each binding puts the final group first. -/
private def splitRows (s : Split) (c : Bytes.Contract) : Rows :=
  middle c s.rest ++ (s.back.flatMap dest).reverse ++ (s.front.flatMap dest).reverse

/-- Every local address names a single view and cannot shadow a host. -/
private def Fresh (hosts : Rows) (l : Layout) : Prop :=
  (l.views.map Prod.fst).Nodup ∧
  ∀ i ∈ l.views.map Prod.fst, i ∉ hosts.map Prod.fst

/-- A sequence succeeds just when the first check gives an intermediate
value that the next check accepts. An error stops either direction. -/
private theorem passes {α β : Type} {a : Except String α} {k : α → Except String β} {b : β} :
    (a >>= k) = .ok b ↔ ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a <;> simp [bind, Except.bind]

/-- A successful field check introduces the address of a borrowed span
even if its length is zero. The other fields preserve all view keys. -/
private theorem field_rows (pos : Nat) (start : Layout) (f : Field)
    (stop : Nat) (result : Layout) (ok : Check.field (pos, start) f = .ok (stop, result)) :
    stop = pos + f.bits ∧ result.views = dest f ++ start.views := by
  cases f <;> simp [Check.field] at ok <;> split at ok <;> try contradiction
  all_goals try split at ok <;> try contradiction
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨rfl, rfl⟩

/-- Reading fields from left to right and prepending each new entry
leaves the new keys in reverse order ahead of the old entries. -/
private theorem fields_rows (fs : List Field) (p : Nat) (start : Layout)
    (q : Nat) (result : Layout) (ok : fs.foldlM Check.field (p, start) = .ok (q, result)) :
    q = p + (fs.map Field.bits).sum ∧ result.views = (fs.flatMap dest).reverse ++ start.views := by
  induction fs generalizing p start with
  | nil =>
    change Except.ok (p, start) = _ at ok
    cases ok
    simp
  | cons f fs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨j, mid⟩, head, tail⟩ := passes.mp ok

    -- Starting the tail at the intermediate cursor puts its bindings
    -- before the first field's zero or one destination.
    obtain ⟨rfl, first⟩ := field_rows _ _ _ _ _ head
    obtain ⟨rfl, final⟩ := ih _ mid tail
    rw [final, first]
    cases f <;> simp [dest, Nat.add_assoc]

/-- The alignment check at the end of a side can reject it, but cannot
change the bindings of an accepted side. -/
private theorem side_rows (fs : List Field) (start result : Layout) (n : Nat)
    (ok : Check.side fs start = .ok (n, result)) :
    n = (fs.map Field.bits).sum / 8 ∧ result.views = (fs.flatMap dest).reverse ++ start.views := by
  unfold Check.side at ok
  obtain ⟨⟨pos, mid⟩, checked, aligned⟩ := passes.mp ok
  simp only at aligned
  split at aligned
  · contradiction
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj aligned)
  obtain ⟨rfl, rows⟩ := fields_rows _ _ _ _ _ checked
  simp [rows]

/-- The fixed ends have the same byte counts for every source length.
Each side was checked separately for a whole number of bytes. -/
private def used (s : Split) : Nat :=
  (s.front.map Field.bits).sum / 8 + (s.back.map Field.bits).sum / 8

/-- Remove the fixed byte count from the source contract, keeping
its distinction between an exact size and a maximum. -/
private def remaining (src : Bytes.Contract) (n : Nat) : Bytes.Contract :=
  let k := (src.limit.toNat - n).toUInt64
  match src with
  | .exact _ => .exact k
  | .bounded _ => .bounded k

/-- The middle contract depends on the lengths of both ends. Its
destination depends only on whether the pattern names that view. -/
private theorem split_rows (s : Split) (src : Bytes.Contract) (l : Layout)
    (ok : s.check src = .ok l) :
    l.front + l.back = used s ∧ l.views = splitRows s (remaining src (used s)) := by
  unfold Split.check at ok
  simp only at ok
  split at ok
  · contradiction
  obtain ⟨⟨p, a⟩, front, rest⟩ := passes.mp ok
  obtain ⟨⟨q, b⟩, back, last⟩ := passes.mp rest
  obtain ⟨rfl, before⟩ := side_rows _ _ _ _ front
  obtain ⟨rfl, after⟩ := side_rows _ _ _ _ back

  -- The exact case can still fail if a suffix remains or the fixed
  -- fields do not exhaust the input. On every surviving path, replace
  -- the two intermediate layouts with their lists of field contracts.
  simp only at last
  split at last
  · contradiction
  cases h : s.rest <;> simp only [h] at last
  · split at last
    · split at last
      · split at last
        · cases last
          simp [splitRows, h, middle, before, after, used]
        · contradiction
      · cases last
        simp [splitRows, h, middle, before, after, used]
    · contradiction
  · cases last
    simp [splitRows, h, middle, before, after, used]
  · cases last
    cases src <;> simp [splitRows, h, middle, before, after, used, remaining]

/-- A matching key in the projection would come from a matching row. -/
private theorem absent {i : UInt8} {rows : Rows}
    (h : ∀ c, (i, c) ∉ rows) : i ∉ rows.map Prod.fst := by
  intro mem
  obtain ⟨row, belongs, rfl⟩ := List.mem_map.mp mem
  exact h row.2 belongs

/-- Every insertion checks both the accumulated view bank and the host
addresses. Thus even two captures in the same split cannot alias. -/
private theorem install_views (hosts rows : Rows) (start result : Layout)
    (fresh : Fresh hosts start) (ok : rows.foldlM (Check.addView hosts) start = .ok result) :
    Fresh hosts result ∧
      result.views.Perm (rows ++ start.views) := by
  induction rows generalizing start with
  | nil =>
    change Except.ok start = _ at ok
    cases ok
    exact ⟨fresh, .refl _⟩
  | cons x rows ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, head, tail⟩ := passes.mp ok
    unfold Check.addView at head
    split at head
    · contradiction
    split at head
    · contradiction
    rename_i unique
    simp at unique
    cases head

    -- Both lookups failed. Previously inserted views retain their
    -- addresses, so the tail can start with this larger fresh layout.
    have next : Fresh hosts { start with views := x :: start.views } := by
      refine ⟨List.nodup_cons.mpr ⟨absent unique.1, fresh.1⟩, ?_⟩
      intro i mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact absent unique.2
      · exact fresh.2 i old

    -- Later insertions put the first key behind them. Move that key
    -- back to the front to compare with the original row list.
    obtain ⟨done, perm⟩ := ih _ next tail
    exact ⟨done, perm.trans List.perm_middle⟩

/-- Installing an integer changes only the word bank. The remaining
integers therefore start with the very same views. -/
private theorem install_words (words : List UInt8) (start result : Layout)
    (ok : words.foldlM Check.addWord start = .ok result) : result.views = start.views := by
  induction words generalizing start with
  | nil =>
    change Except.ok start = _ at ok
    cases ok
    rfl
  | cons i words ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, head, tail⟩ := passes.mp ok
    unfold Check.addWord at head
    split at head
    · contradiction
    split at head
    · contradiction
    cases head
    have same := ih _ tail
    exact same

/-- Ignore the resource counters and the integer bank. What remains
is the set of destinations introduced by this split and its predecessors. -/
private theorem extend_rows (hosts : Rows) (s : Split) (start result : Layout)
    (fresh : Fresh hosts start) (ok : Check.extend hosts start s = .ok result) :
    Fresh hosts result ∧ ∃ src, (s.source, src) ∈ start.views ++ hosts ∧
      result.views.Perm (splitRows s (remaining src (used s)) ++ start.views) := by
  unfold Check.extend at ok
  split at ok
  · rename_i src found
    obtain ⟨localLayout, checked, tail⟩ := passes.mp ok
    simp only at tail
    split at tail
    · contradiction
    obtain ⟨mid, views, words⟩ := passes.mp tail
    obtain ⟨stillFresh, perm⟩ := install_views hosts _ _ _ (by exact fresh) views

    -- Recover the parent contract from the lookup. The next split
    -- can rely on exactly this row when it checks the parent bytes.
    have mem : (s.source, src) ∈ start.views ++ hosts := by
      obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp found
      rw [eq]
      simp

    -- Installing words preserves the rows obtained from both ends
    -- and the optional middle, even if a word shares a slot number.
    unfold Fresh
    rw [install_words _ _ _ words]
    rw [(split_rows _ _ _ checked).2] at perm
    exact ⟨stillFresh, src, mem, perm⟩
  · contradiction

/-- Checking preserves freshness, independently of any host input. -/
private theorem checked_splits (hosts : Rows) (ss : List Split) (start result : Layout)
    (fresh : Fresh hosts start) (ok : ss.foldlM (Check.extend hosts) start = .ok result) :
    Fresh hosts result := by
  induction ss generalizing start with
  | nil =>
    change Except.ok start = _ at ok
    cases ok
    exact fresh
  | cons s ss ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, head, tail⟩ := passes.mp ok
    exact ih _ (extend_rows _ _ _ _ fresh head).1 tail

/-- Starting with an empty bank gives fresh locals after validation. -/
private theorem checked_fresh {hosts : Rows} {ss : List Split} {l : Layout}
    (ok : check hosts ss = .ok l) : Fresh hosts l := by
  unfold check at ok
  split at ok
  · contradiction
  exact checked_splits hosts ss {} l (by simp [Fresh]) ok

/-- The wire decoder compares adjacent keys. Transitivity carries
each comparison forward to all later host slots. -/
private theorem host_order (hosts : Rows) (ok : Bytes.ordered hosts = true) :
    (hosts.map Prod.fst).Pairwise (· < ·) := by
  induction hosts with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [Bytes.ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
      have tail := ih ok.2
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      intro i mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ok.1
      · exact UInt8.lt_trans ok.1 ((List.pairwise_cons.mp tail).1 i later)

/-- Hosts and local views share exactly 256 possible addresses.
A validated body therefore fits the decoder's contract table even
when it uses every address. No successful match is required. -/
theorem check_length {hosts : List (UInt8 × Bytes.Contract)} {splits : List Split} {layout : Layout}
    (ordered : Bytes.ordered hosts = true) (ok : check hosts splits = .ok layout) :
    (hosts ++ layout.views).length ≤ 256 := by
  obtain ⟨locals, separate⟩ := checked_fresh ok
  have distinct : (hosts.map Prod.fst).Nodup :=
    (host_order hosts ordered).imp (fun h => UInt8.ne_of_lt h)
  have all : ((hosts ++ layout.views).map Prod.fst).Nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨distinct, locals, fun i hi j mem eq => separate j mem (eq ▸ hi)⟩
  -- Each address occurs at its own index in the complete enumeration.
  have covers : (hosts ++ layout.views).map Prod.fst ⊆ (List.range 256).map Nat.toUInt8 := by
    intro i _
    exact List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.toNat_lt, by simp⟩
  simpa using all.length_le_of_subset covers

/-- Key agreement and representable lengths follow from recognition
alone. A derived contract, however, can rely on a host bound. Keep the
latter conclusion conditional on host admission throughout the fold. -/
private structure Realizes (admitted : Prop) (views : List (UInt8 × List UInt8)) (rows : Rows) : Prop where
  small : ∀ row ∈ views, row.2.length < 2^64
  same : (views.map Prod.fst).Perm (rows.map Prod.fst)
  fits : admitted → ∀ row ∈ rows, ∃ bytes, (row.1, bytes) ∈ views ∧ row.2.accepts bytes.length

variable {admitted : Prop} {rows : Rows} {views : List (UInt8 × List UInt8)}

/-- A permutation of contracts preserves the witnesses for every row.
It also preserves the list of keys up to the same permutation. -/
private theorem Realizes.perm {other : Rows} (r : Realizes admitted views rows)
    (p : rows.Perm other) : Realizes admitted views other :=
  ⟨r.small, r.same.trans (p.map _), fun h row mem => r.fits h row (p.mem_iff.mpr mem)⟩

/-- Pair a fresh contract with its actual bytes. Old rows still have
their witnesses, even before using uniqueness to justify a lookup. -/
private theorem Realizes.cons (r : Realizes admitted views rows) (i : UInt8) (bytes : List UInt8)
    (c : Bytes.Contract) (bound : bytes.length < 2^64) (fits : admitted → c.accepts bytes.length) :
    Realizes admitted ((i, bytes) :: views) ((i, c) :: rows) := by
  refine ⟨?_, .cons i r.same, ?_⟩
  · intro row mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact bound
    · exact r.small row old
  · intro h row mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨bytes, .head _, fits h⟩
    · obtain ⟨ys, present, valid⟩ := r.fits h row old
      exact ⟨ys, .tail _ present, valid⟩

/-- Only a take adds a view. A successful span contains exactly the
requested byte count, which already fits in a word. -/
private theorem capture_rows (read : Reader) (xs : List UInt8) (p : Nat) (acc : Captures)
    (f : Field) (q : Nat) (result : Captures) (r : Realizes admitted acc.views rows)
    (ok : capture read xs p acc f = some (q, result)) :
    Realizes admitted result.views (dest f ++ rows) := by
  cases f with
  | skip | discard =>
    cases ok
    exact r
  | bind =>
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp ok
    cases last
    exact r
  | literal =>
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp tail
    cases last
    exact r
  | take i n =>
    obtain ⟨bytes, spanOk, last⟩ := Option.bind_eq_some_iff.mp ok
    cases last
    have exactLen := (span_iff.mp spanOk).2.2
    exact r.cons i bytes (.exact n) (by rw [exactLen]; exact n.toNat_lt) (fun _ => exactLen)

/-- The recognizer prepends the same keys as the field checker. Each
step carries the contracts on old and new views into the tail. -/
private theorem captured_fields (read : Reader) (xs : List UInt8) (fs : List Field)
    (p : Nat) (acc : Captures) (q : Nat) (result : Captures) (r : Realizes admitted acc.views rows)
    (ok : fs.foldlM (fun (off, c) f => capture read xs off c f) (p, acc) = some (q, result)) :
    Realizes admitted result.views ((fs.flatMap dest).reverse ++ rows) := by
  induction fs generalizing p acc rows with
  | nil =>
    change some (p, acc) = _ at ok
    cases ok
    exact r
  | cons f fs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨j, mid⟩, head, tail⟩ := Option.bind_eq_some_iff.mp ok
    have next := capture_rows _ _ _ _ _ _ _ r head
    have done := ih _ _ next tail
    cases f <;> simpa [dest] using done

/-- A successful final cursor check returns the field captures unchanged. -/
private theorem captured_side (read : Reader) (xs : List UInt8) (acc : Captures)
    (fs : List Field) (result : Captures) (r : Realizes admitted acc.views rows)
    (ok : captureAll read xs acc fs = some result) :
    Realizes admitted result.views ((fs.flatMap dest).reverse ++ rows) := by
  obtain ⟨⟨pos, fin⟩, fields, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp tail
  cases last
  exact captured_fields _ _ _ _ _ _ _ r fields

/-- Subtracting the same number of bytes from an equality gives an
equality, while an upper bound gives an upper bound. The smaller count
still fits in a word, so the contract conversion cannot truncate. -/
private theorem remaining_accepts {src : Bytes.Contract} {len : Nat}
    (accepted : src.accepts len) (n : Nat) : (remaining src n).accepts (len - n) := by
  cases src with
  | exact k | bounded k =>
    have fits : k.toNat - n < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.toNat_lt
    have round : (k.toNat - n).toUInt64.toNat = k.toNat - n := Nat.mod_eq_of_lt fits
    simp only [Bytes.Contract.accepts, remaining, Bytes.Contract.limit, round] at *
    omega

/-- Host admission identifies a present value at each declared slot,
including slots with an exact length of zero. -/
private def HostsOK (hosts : Rows) (xs : Bytes.Table) :=
  ∀ row ∈ hosts, ∃ bytes, xs[row.1.toNat]? = some bytes ∧ row.2.accepts bytes.length

/-- The next split consults the capture bank first, then the host.
Freshness makes this lookup select the contract's own witness. -/
private theorem source_accepts {hosts : Rows} {xs : Bytes.Table} {l : Layout}
    (fresh : Fresh hosts l) (r : Realizes (HostsOK hosts xs) views l.views)
    (valid : HostsOK hosts xs) {row : UInt8 × Bytes.Contract} (mem : row ∈ l.views ++ hosts) :
    ∃ bytes, (views.lookup row.1 <|> xs[row.1.toNat]?) = some bytes ∧ row.2.accepts bytes.length := by
  rcases List.mem_append.mp mem with localRow | hostRow
  · obtain ⟨bytes, found, fits⟩ := r.fits valid row localRow
    have hit := Surface.capture_lookup _ (r.same.nodup_iff.mpr fresh.1) _ _ found
    exact ⟨bytes, by rw [hit]; rfl, fits⟩
  · obtain ⟨bytes, found, fits⟩ := valid row hostRow
    have miss : views.lookup row.1 = none := by
      apply List.lookup_eq_none_iff.mpr
      intro v hv
      apply bne_iff_ne.mpr
      intro eq
      exact fresh.2 _ (r.same.mem_iff.mp (List.mem_map_of_mem hv)) (eq ▸ List.mem_map_of_mem hostRow)
    exact ⟨bytes, by rw [miss, found]; rfl, fits⟩

/-- A cut never makes a view larger than its parent. If the host
was admitted, the middle also satisfies the derived contract. -/
private theorem captured_split (read : Reader) (xs : Bytes.Table) (acc : Captures)
    (s : Split) (result : Captures) (hosts : Rows) (start : Layout) (src : Bytes.Contract)
    (fresh : Fresh hosts start) (r : Realizes (HostsOK hosts xs) acc.views start.views)
    (mem : (s.source, src) ∈ start.views ++ hosts)
    (ok : recognizeOne read xs acc s = some result) :
    Realizes (HostsOK hosts xs) result.views (splitRows s (remaining src (used s)) ++ start.views) := by
  obtain ⟨input, found, guarded⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, bound, checked⟩ := Option.bind_eq_some_iff.mp guarded
  obtain ⟨a, actual, splitOk⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨⟨front, mid, back⟩, cutOk, sides⟩ := Option.bind_eq_some_iff.mp splitOk
  obtain ⟨first, frontOk, backOk⟩ := Option.bind_eq_some_iff.mp sides

  -- Recognition checks a concrete length. Its fixed end widths are
  -- the same ones used when checking the possibly bounded source.
  have extent : a.front + a.back = used s := by
    cases h : s.check (.exact input.length.toUInt64) with
    | error => simp [h, Except.toOption] at actual
    | ok l =>
      simp [h, Except.toOption] at actual
      subst l
      exact (split_rows _ _ _ h).1
  have size := (cut_length cutOk (Nat.le_refl _)).1
  rw [extent] at size
  have short : input.length < 2^64 := by
    by_cases fits : input.length < 2^64
    · exact fits
    · simp [guard, fits] at bound

  -- If the parent meets its contract, subtracting the two fixed ends
  -- yields the precise equality or inequality the middle requires.
  let c := remaining src (used s)
  have fits : HostsOK hosts xs → c.accepts mid.length := by
    intro valid
    obtain ⟨ys, lookup, accepts⟩ := source_accepts fresh r valid mem
    rw [show ys = input from Option.some.inj (lookup.symm.trans found)] at accepts
    rw [size]
    exact remaining_accepts accepts _

  -- The reader prepends the suffix to the middle, while the checker
  -- prepends the middle to the suffix. Swap just these two groups.
  have before := captured_side _ _ _ _ _ r frontOk
  let next := match s.rest with
    | .bind i => { first with views := (i, mid) :: first.views }
    | _ => first
  have added : Realizes (HostsOK hosts xs) next.views
      (middle c s.rest ++ ((s.front.flatMap dest).reverse ++ start.views)) := by
    unfold next
    cases s.rest with
    | exact | discard => exact before
    | bind i => exact before.cons i mid c (by omega) fits
  have after := captured_side read back next s.back result added backOk
  apply after.perm
  simp only [splitRows, ← List.append_assoc]
  exact (List.perm_append_comm.append_right _).append_right _

/-- The checker and reader advance in lockstep. At every split the
newly checked source can be found in the host or a previous group.
Both traversals therefore leave matching banks for the next split. -/
private theorem captured_splits (read : Reader) (xs : Bytes.Table) (ss : List Split)
    (hosts : Rows) (start finish : Layout) (acc result : Captures)
    (fresh : Fresh hosts start) (r : Realizes (HostsOK hosts xs) acc.views start.views)
    (ok : ss.foldlM (Check.extend hosts) start = .ok finish)
    (recog : ss.foldlM (recognizeOne read xs) acc = some result) :
    Realizes (HostsOK hosts xs) result.views finish.views := by
  induction ss generalizing start acc with
  | nil =>
    change Except.ok start = _ at ok
    change some acc = _ at recog
    cases ok
    cases recog
    exact r
  | cons s ss ih =>
    rw [List.foldlM_cons] at ok recog
    obtain ⟨l, first, rest⟩ := passes.mp ok
    obtain ⟨c, head, tail⟩ := Option.bind_eq_some_iff.mp recog
    obtain ⟨next, src, mem, perm⟩ := extend_rows _ _ _ _ fresh first
    have step := captured_split read xs acc s c hosts start src fresh r mem head
    exact ih l c next (step.perm perm.symm) rest tail

/-- Both banks start empty. The fold's invariant gives a witness for
every local contract as soon as its host preconditions hold. -/
private theorem realized {hosts : Rows} {splits : List Split} {layout : Layout}
    {xs : Bytes.Table} {c : Captures}
    (ok : check hosts splits = .ok layout) (recog : recognize splits xs = some c) :
    Realizes (HostsOK hosts xs) c.views layout.views := by
  unfold check at ok
  split at ok
  · contradiction
  exact captured_splits extract xs splits hosts {} layout {} c (by simp [Fresh])
    ⟨by simp, .refl _, by simp⟩ ok recog

/-- Successful recognition fills every declared local view exactly once,
never reuses a host address, and stores only word-sized lengths. Both
the static and dynamic traversals agree with the same source fields. -/
theorem recognize_keys {hosts : List (UInt8 × Bytes.Contract)} {splits : List Split} {layout : Layout}
    {xs : Bytes.Table} {c : Captures}
    (ok : check hosts splits = .ok layout) (recog : recognize splits xs = some c) :
    (c.views.map Prod.fst).Nodup ∧ (c.views.map Prod.fst).Perm (layout.views.map Prod.fst) ∧
      (∀ i ∈ c.views.map Prod.fst, i ∉ hosts.map Prod.fst) ∧ (∀ row ∈ c.views, row.2.length < 2^64) := by
  obtain ⟨unique, separate⟩ := checked_fresh ok
  obtain ⟨small, same, _⟩ := realized ok recog
  exact ⟨same.nodup_iff.mpr unique, same, fun i h => separate i (same.mem_iff.mp h), small⟩

/-- Admission and successful recognition imply every length check of
the decision, including bounded middles reused as later inputs. -/
theorem recognize_lengths {hosts : List (UInt8 × Bytes.Contract)} {splits : List Split} {layout : Layout}
    {xs : Bytes.Table} {c : Captures}
    (ok : check hosts splits = .ok layout) (recog : recognize splits xs = some c)
    (covered : ∀ row ∈ hosts, row.1.toNat < xs.length)
    (accepted : ∀ row ∈ hosts, row.2.accepts (xs[row.1.toNat]?.getD []).length) :
    ∀ row ∈ hosts ++ layout.views, row.2.accepts ((c.table xs)[row.1.toNat]?.getD []).length := by
  have valid : HostsOK hosts xs := by
    intro row mem
    have found := List.getElem?_eq_getElem (covered row mem)
    exact ⟨_, found, by simpa only [found, Option.getD_some] using accepted row mem⟩

  -- Reuse the source lookup property at the end of the fold. The
  -- overlay has exactly the same preference for captured bytes.
  intro row mem
  obtain ⟨bytes, found, fits⟩ := source_accepts (checked_fresh ok) (realized ok recog)
    valid (List.perm_append_comm.mem_iff.mp mem)
  rw [Captures.table, overlay_lookup]
  cases h : c.views.lookup row.1 with
  | some ys =>
    rw [h] at found
    cases found
    exact fits
  | none =>
    rw [h] at found
    change xs[row.1.toNat]? = some bytes at found
    rw [found]
    exact fits

end Shikaku.Pattern
