import Shikaku.Reference
import Shikaku.Specialize

/-!
# Compiling ShellGuard's status check

Suppose a reader asks about a pending job and the reply needs a retry.
We need a fresh authorization decision for the retry, but the label must
describe the job at admission. What if the grant expires in between?
`decision_iff` establishes the decision for one sample. `packets_eq`
connects every reply to the reference model, where `expired_denies`
rules out disclosing even a cached Pending label after grant expiry.

Follow [status.shk](../../examples/status.shk) and its
[core expansion](../../examples/status.core.shk) through `policy` and
`facts`, then compare `policy_iff` with `allowed` in the independent
[reference model](Reference.lean). The [binding table](../../docs/DESIGN.md#shellguard-bindings)
is the contract a host must honor. The proofs cover the Lean VM and
modeled host. The [Rust example](../../rust/examples/status.rs) checks
admission and delivery decisions on a synthetic exchange.
-/

set_option autoImplicit false

namespace Shikaku.Status

open ShellGuard

/-- Typed counterpart of the three requirements in `status`. Preserve
the grouping `eligible AND (matches AND valid)` because regrouping can
change where the compiler emits its `and` instructions. [Check.lean](../Check.lean)
compares both source files' compiled bytes against `program` below. -/
def policy : Expr .flag :=
  .and
    -- eligible combines a bound, unrevoked exchange with reader != owner.
    (.and (.and (.flag 0) (.not (.flag 1)))
          (.not (.eqWord (.word 0) (.word 1))))

    (.and
      -- matches checks the subject, job, and window. Only the subject is
      -- a word. The two identifier comparisons each use all 16 bytes.
      (.and (.eqWord (.word 2) (.word 0))
            (.and (.eqId (.ident 0) (.ident 1)) (.eqId (.ident 2) (.ident 3))))

      -- valid reads the same Unix sample twice for the two certificate
      -- bounds. The separate within test measures elapsed ticks.
      (.and (.and (.le (.word 3) (.word 4)) (.lt (.word 4) (.word 5)))
            (.within (.word 6) (.word 7) (.word 8))))

/-- Reuse the bytes and their length proof when converting a protocol ID
to the core representation. No byte order conversion is involved. -/
def identifier (x : ShellGuard.Id) : Identifier := ⟨x.bytes, x.width⟩

/-- Read alongside the `entry status` block. `g` supplies grant fields,
`q` the signed request, and `t` the current sample. For instance, `word:2`
must hold `q.subject` because `matches` compares it with `word:0`, the
granted reader. The bytecode alone cannot detect swapped bindings.

Each wildcard fills the last used slot and all higher indices to make a
total function. This program reads only flags 0 and 1, words 0 through 8,
and IDs 0 through 3. The Rust example supplies exactly those slots. -/
def facts (g : Grant) (q : Query) (t : Sample) : Facts where
  flags
    | 0 => t.bound
    | _ => t.revoked
  words
    | 0 => g.reader
    | 1 => g.owner
    | 2 => q.subject
    | 3 => q.validFrom
    | 4 => t.unix
    | 5 => q.validUntil
    | 6 => g.claimed
    | 7 => g.lifetime
    | _ => t.elapsed
  ids
    | 0 => identifier q.job
    | 1 => identifier g.job
    | 2 => identifier t.window
    | _ => identifier g.window

/-- Conversion preserves and reflects equality. Unpack each record and
both equalities reduce to equality of the byte lists. Proofs of the same
length constraint cannot distinguish two otherwise equal records. -/
theorem same_id (x y : ShellGuard.Id) : identifier x = identifier y ↔ x = y := by
  cases x
  cases y
  simp [identifier]

/-- Compare the source expression directly with the independent relation.
This checks all grant, query, and sample values, including empty windows. -/
theorem policy_iff (g : Grant) (q : Query) (t : Sample) :
    policy.eval (facts g q t) = true ↔ allowed g q t := by
  -- Expand every load using facts. The two identifier comparisons now
  -- have the protocol meaning by same_id. Regrouping the conjunctions
  -- exposes exactly the clauses of allowed, in the same order.
  simp [policy, Expr.eval, facts, allowed, same_id, and_assoc]

/-- Pin the bytes independently of the compiler. Read the body in
[opcode and operand pairs](../../docs/GRAMMAR.md#bytecode). For example,
the first four pairs load `bound` and `revoked`, negate the top flag,
and combine the flags. The final three `6, 0` pairs finish `valid`,
combine it with `matches`, then combine that result with `eligible`. -/
def program : List UInt8 := [
  0x53, 0x48, 0x4b, 1,
  1, 0, 1, 1, 5, 0, 6, 0,
  2, 0, 2, 1, 8, 0, 5, 0, 6, 0,
  2, 2, 2, 0, 8, 0,
  3, 0, 3, 1, 9, 0, 3, 2, 3, 3, 9, 0, 6, 0, 6, 0,
  2, 3, 2, 4, 11, 0, 2, 4, 2, 5, 10, 0, 6, 0,
  2, 6, 2, 7, 2, 8, 12, 0, 6, 0, 6, 0, 6, 0
]

/-- Lean can compute the entire assembly result. `rfl` checks it agrees
with this specific literal, including the header and reserved operands. -/
theorem assembled : assemble policy = some program := by rfl

/-- Charge for 34 instructions. At two bytes each plus a four-byte
header the corresponding program takes 72 bytes. -/
theorem cost : (compile policy).length = 34 := by rfl

/-- Run one check with the exact instruction budget. The VM distinguishes
`some false` (denied) from `none` (execution failed). -/
def check (g : Grant) (q : Query) (t : Sample) : Option Bool :=
  execute (facts g q t) program 34

/-- Assembly succeeded and `cost` supplies the budget bound. The general
compiler theorem therefore rules out `none` on every total input and
identifies the Boolean result with the source expression. -/
theorem check_exact (g : Grant) (q : Query) (t : Sample) :
    check g q t = some (policy.eval (facts g q t)) :=
  bytecode_correct _ _ _ _ assembled (Nat.le_of_eq cost)

/-- The main policy guarantee. Replace execution with the source answer,
cancel `some` on both sides, then use `policy_iff`. Reading `↔` left to
right rules out false grants. Right to left rules out false denials. -/
theorem decision_iff (g : Grant) (q : Query) (t : Sample) :
    check g q t = some true ↔ allowed g q t := by
  rw [check_exact, Option.some.injEq, policy_iff]

/-- [Symbolically executing](../../docs/DESIGN.md#specializing-a-fixed-program)
the fixed bytes recovers the original tree, including its grouping. -/
theorem specialized : specialize program 34 = some policy := by rfl

/-- The general specialization theorem replaces evaluation of that tree
with VM execution, so `decision_iff` applies directly. This result stops
before printing the recovered expression as Rust. -/
theorem specialized_iff (g : Grant) (q : Query) (t : Sample) :
    (specialize program 34).map (fun p => p.eval (facts g q t)) = some true ↔
      allowed g q t := by
  rw [specialize_correct]
  exact decision_iff g q t

/-- Cache only the admission summary. A new sample rechecks authority
before each reply, without reading the private command again. -/
def packets (g : Grant) (p : Phase) (x : Exchange) : List Bytes :=
  -- If admission fails, no later check can turn this none into a label.
  let receipt := if check g x.query x.admission = some true then
      some (summary x.admission.elapsed p) else none

  -- Recheck each delivery using its own clocks. Only the permission can
  -- change on retry. The summary still describes the admission instant.
  x.deliveries.map fun d =>
    encode x.query (if check g x.query d = some true then receipt else none)

/-- The bytes agree even if the certificate or grant expires between
admission and delivery. Denials share the reference refusal encoding. -/
theorem packets_eq (g : Grant) (p : Phase) (x : Exchange) :
    packets g p x = replies g p x := by
  -- decision_iff replaces the compiled checks with allowed, and live_iff
  -- does the same for the reference checks. The remaining code uses the
  -- same admission label and packet encoder on both sides.
  simp only [packets, replies, snapshot, deliver, decision_iff, live_iff]

/-- Pair the untouched owner state with one ordered reply list per exchange.
Only the second component is the reader's public transcript. -/
def observe (g : Grant) (p : Phase) (xs : List Exchange) : Phase × Transcript :=
  (p, xs.map (packets g p))

/-- Fulfill both clauses of the independent host contract. The state
clause holds by construction (`rfl`). For the transcript, compare one
exchange at a time, first to `replies` and then to the specified bytes. -/
theorem refines (g : Grant) (p : Phase) (xs : List Exchange) :
    Refines g p xs (observe g p xs) := by
  refine ⟨rfl, ?_⟩
  exact List.map_congr_left fun x _ => (packets_eq g p x).trans (replies_refine g p x)

/-- Use the reference two-run rule. During staging the summary depends
only on the deadline and admission tick. Different tokens, arguments, and
upload states are indistinguishable for any common sequence of exchanges. -/
theorem noninterference (g : Grant) (deadline : Nat) (left right : Plan)
    (xs : List Exchange) :
    (observe g (.staging deadline left) xs).2 =
    (observe g (.staging deadline right) xs).2 :=
  -- Apply the contract to each run. The remaining premise holds by
  -- computation because summary ignores the plan in both staging states.
  any_refining_pair _ _ _ _ _ _ (refines ..) (refines ..) (by intros; rfl)

/-- Private uploads can occur between reader exchanges. A progress event
replaces only the private plan, while a query uses the compiled predicate
and contributes one list of packets to the public transcript. -/
def history (g : Grant) (deadline : Nat) (p : Plan) : List Event → Transcript
  | [] => []
  | .progress next :: es => history g deadline next es
  | .observe x :: es =>
    packets g (.staging deadline p) x :: history g deadline p es

/-- Show that the compiled host and the reference agree even when the
owner changes the plan between reader exchanges. -/
theorem history_eq (g : Grant) (deadline : Nat) (p : Plan) (es : List Event) :
    history g deadline p es = replay g deadline p es := by
  -- Prove the claim for every starting plan. A progress event needs the
  -- tail hypothesis ih at the replacement plan. An observation uses it
  -- at the same plan, with packets_eq supplying the current reply list.
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [history, replay, packets_eq, ih]

/-- The number, positions, and contents of private updates can differ.
Only the public queries (including clock samples) must be equal. -/
theorem history_noninterference (g : Grant) (deadline : Nat) (left right : Plan)
    (xs ys : List Event) (same : publicQueries xs = publicQueries ys) :
    history g deadline left xs = history g deadline right ys := by
  -- Translate both histories to the reference model. Its erasure proof
  -- already shows why the same public queries suffice for byte equality.
  rw [history_eq, history_eq]
  exact ShellGuard.history_noninterference g deadline left right xs ys same

end Shikaku.Status
