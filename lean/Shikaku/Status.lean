import Shikaku.Reference
import Shikaku.Specialize

/-!
# Compiling ShellGuard's status check

The reader gets a Boolean decision about a single clock sample. The host
checks admission and delivery separately. Private command data is absent
from the policy inputs. The existing ShellGuard specification supplies
the independent predicate, phase projection, and packet encoding.
-/

set_option autoImplicit false

namespace Shikaku.Status

open ShellGuard

/-- Typed counterpart of `examples/status.shikaku`. The fixture check
compares the text compiler's output with these exact program bytes. -/
def policy : Expr .flag :=
  .and
    (.and (.and (.flag 0) (.not (.flag 1)))
          (.not (.eqWord (.word 0) (.word 1))))
    (.and
      (.and (.eqWord (.word 2) (.word 0))
            (.and (.eqId (.ident 0) (.ident 1)) (.eqId (.ident 2) (.ident 3))))
      (.and (.and (.le (.word 3) (.word 4)) (.lt (.word 4) (.word 5)))
            (.within (.word 6) (.word 7) (.word 8))))

def identifier (x : ShellGuard.Id) : Identifier := ⟨x.bytes, x.width⟩

/-- The binding contract for this program. Unused indices in the total
model are arbitrary. The Rust example supplies only the slots used. -/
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

theorem same_id (x y : ShellGuard.Id) : identifier x = identifier y ↔ x = y := by
  cases x
  cases y
  simp [identifier]

/-- Compare the source expression directly with the independent relation.
This checks all grant, query, and sample values, including empty windows. -/
theorem policy_iff (g : Grant) (q : Query) (t : Sample) :
    policy.eval (facts g q t) = true ↔ allowed g q t := by
  simp [policy, Expr.eval, facts, allowed, same_id, and_assoc]

/-- Pin the bytes independently of the compiler. Each line after the
header ends at a predicate boundary in the source. A silent change to
either the policy or the wire format must break `assembled`. -/
def program : List UInt8 := [
  0x53, 0x48, 0x4b, 1,
  1, 0, 1, 1, 5, 0, 6, 0,
  2, 0, 2, 1, 8, 0, 5, 0, 6, 0,
  2, 2, 2, 0, 8, 0,
  3, 0, 3, 1, 9, 0, 3, 2, 3, 3, 9, 0, 6, 0, 6, 0,
  2, 3, 2, 4, 11, 0, 2, 4, 2, 5, 10, 0, 6, 0,
  2, 6, 2, 7, 2, 8, 12, 0, 6, 0, 6, 0, 6, 0
]

-- Definitional equality reduces the typed program and compares all bytes.
theorem assembled : assemble policy = some program := by rfl

theorem cost : (compile policy).length = 34 := by rfl

def check (g : Grant) (q : Query) (t : Sample) : Option Bool :=
  execute (facts g q t) program 34

/-- This particular program always finishes on total inputs. -/
theorem check_exact (g : Grant) (q : Query) (t : Sample) :
    check g q t = some (policy.eval (facts g q t)) :=
  bytecode_correct _ _ _ _ assembled (Nat.le_of_eq cost)

/-- The principal review target: neither a spurious grant nor a spurious
denial is consistent with this theorem and the reference assumptions. -/
theorem decision_iff (g : Grant) (q : Query) (t : Sample) :
    check g q t = some true ↔ allowed g q t := by
  rw [check_exact, Option.some.injEq, policy_iff]

/-- Specializing the pinned bytes recovers the original tree exactly. -/
theorem specialized : specialize program 34 = some policy := by rfl

/-- The specialized decision agrees with the independent specification. -/
theorem specialized_iff (g : Grant) (q : Query) (t : Sample) :
    (specialize program 34).map (fun p => p.eval (facts g q t)) = some true ↔
      allowed g q t := by
  rw [specialize_correct]
  exact decision_iff g q t

/-- Cache only the admission summary. A new sample rechecks authority
before each reply, without reading the private command again. -/
def packets (g : Grant) (p : Phase) (x : Exchange) : List Bytes :=
  let receipt := if check g x.query x.admission = some true then
      some (summary x.admission.elapsed p) else none
  x.deliveries.map fun d =>
    encode x.query (if check g x.query d = some true then receipt else none)

/-- The bytes agree even if the certificate or grant expires between
admission and delivery. Denials share the reference refusal encoding. -/
theorem packets_eq (g : Grant) (p : Phase) (x : Exchange) :
    packets g p x = replies g p x := by
  simp only [packets, replies, snapshot, deliver, decision_iff, live_iff]

def observe (g : Grant) (p : Phase) (xs : List Exchange) : Phase × Transcript :=
  (p, xs.map (packets g p))

theorem refines (g : Grant) (p : Phase) (xs : List Exchange) :
    Refines g p xs (observe g p xs) := by
  refine ⟨rfl, ?_⟩
  exact List.map_congr_left fun x _ => (packets_eq g p x).trans (replies_refine g p x)

/-- Use the reference two-run rule. During staging, only the deadline
can affect the public summary. Different tokens, arguments, and upload
states are indistinguishable for any common sequence of exchanges. -/
theorem noninterference (g : Grant) (deadline : Nat) (left right : Plan)
    (xs : List Exchange) :
    (observe g (.staging deadline left) xs).2 =
    (observe g (.staging deadline right) xs).2 :=
  any_refining_pair _ _ _ _ _ _ (refines ..) (refines ..) (by intros; rfl)

/-- Private uploads can occur between reader exchanges. A progress event
replaces only the private plan, while a query uses the compiled predicate
and contributes one list of packets to the public transcript. -/
def history (g : Grant) (deadline : Nat) (p : Plan) : List Event → Transcript
  | [] => []
  | .progress next :: es => history g deadline next es
  | .observe x :: es =>
    packets g (.staging deadline p) x :: history g deadline p es

theorem history_eq (g : Grant) (deadline : Nat) (p : Plan) (es : List Event) :
    history g deadline p es = replay g deadline p es := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [history, replay, packets_eq, ih]

/-- The number, positions, and contents of private updates can differ.
Only the public queries (including clock samples) must be equal. -/
theorem history_noninterference (g : Grant) (deadline : Nat) (left right : Plan)
    (xs ys : List Event) (same : publicQueries xs = publicQueries ys) :
    history g deadline left xs = history g deadline right ys := by
  rw [history_eq, history_eq]
  exact ShellGuard.history_noninterference g deadline left right xs ys same

end Shikaku.Status
