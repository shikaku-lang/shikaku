import Std

/-!
# ShellGuard: a reference specification for a restricted status reader

Run with Lean 4.37.1: `lean Shikaku/Reference.lean`. No other packages are needed.

This is an independent model of the experimental command protocol at
iqlusioninc/shellguard, commit 022e7572. See docs/PROTOCOL.md, "Restricted
status query", "Staging and dispatch", and "Jobs test vectors".

We start after authentication, with a single claimed command in a fixed
window. The host supplies two clocks and whether the original authenticated
exchange is still valid. We model the bytes before transport encryption.
Signature checks, routing, the OS, timing, and the Rust implementation are
outside this proof. A dispatch decision is not evidence that a process ran.

Start with `allowed` for the policy and `reader_noninterference` for the
two-run proof. `history_noninterference` also permits different histories
of private staging updates. `owner_preservation` concerns the other direction
of information flow. `Refines` is a target for future implementations.
-/

namespace ShellGuard

abbrev Bytes := List UInt8

/-- A raw protocol identifier, exactly 16 bytes. -/
structure Id where
  bytes : Bytes
  width : bytes.length = 16
  deriving DecidableEq, Repr

/-- A fixed reader grant. There is no replacement within a window. -/
structure Grant where
  window : Id
  job : Id
  owner : Nat
  reader : Nat
  claimed : Nat
  lifetime : Nat

/-- The signed request and the original reader certificate's Unix interval. -/
structure Query where
  attempt : Id
  job : Id
  subject : Nat
  validFrom : Nat
  validUntil : Nat

/-- Elapsed ticks are monotonic. Wall time is in Unix seconds. The host
checks the original exchange, including its binding and cache validity. -/
structure Sample where
  window : Id
  elapsed : Nat
  unix : Nat
  bound : Bool
  revoked : Bool

/-- Authorization policy. Both intervals exclude the right endpoint.
The grant runs from claim, not from the last login or retry. -/
def allowed (g : Grant) (q : Query) (t : Sample) : Prop :=
  t.bound = true ∧ t.revoked = false ∧ g.reader ≠ g.owner ∧
  q.subject = g.reader ∧ q.job = g.job ∧ t.window = g.window ∧
  q.validFrom ≤ t.unix ∧ t.unix < q.validUntil ∧
  g.claimed ≤ t.elapsed ∧ t.elapsed < g.claimed + g.lifetime

/-- Executable check using elapsed age. The lower bound matters: natural
subtraction saturates at zero, which by itself would admit pre-claim times. -/
def live (g : Grant) (q : Query) (t : Sample) : Bool :=
  t.bound && !t.revoked && decide (g.reader ≠ g.owner) &&
  decide (q.subject = g.reader) && decide (q.job = g.job) &&
  decide (t.window = g.window) && decide (q.validFrom ≤ t.unix) &&
  decide (t.unix < q.validUntil) && decide (g.claimed ≤ t.elapsed) &&
  decide (t.elapsed - g.claimed < g.lifetime)

theorem live_iff (g : Grant) (q : Query) (t : Sample) :
    live g q t = true ↔ allowed g q t := by
  have age : (g.claimed ≤ t.elapsed ∧ t.elapsed - g.claimed < g.lifetime) ↔
      (g.claimed ≤ t.elapsed ∧ t.elapsed < g.claimed + g.lifetime) := by
    omega
  simp only [live, allowed, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, and_assoc, age]

/-- All three upload states are private. Only a ready plan can be started. -/
inductive Plan where
  | reserved
  | uploading (partialArgs : Bytes)
  | ready (argv : Bytes) (token : Id)
  deriving DecidableEq, Repr

inductive Phase where
  | staging (deadline : Nat) (plan : Plan)
  | spent (token : Id) (complete : Bool)
  | cancelled
  | retired
  deriving DecidableEq, Repr

/-- The entire lifecycle information declassified to the reader. -/
inductive Summary where
  | pending | dispatchPossible | complete | cancelled | retired
  deriving DecidableEq, Repr

def summary (now : Nat) : Phase → Summary
  | .staging deadline _ => if now < deadline then .pending else .cancelled
  | .spent _ false => .dispatchPossible
  | .spent _ true => .complete
  | .cancelled => .cancelled
  | .retired => .retired

def tag : Summary → UInt8
  | .pending => 0
  | .dispatchPossible => 1
  | .complete => 2
  | .cancelled => 3
  | .retired => 4

/-- The Jobs marker applies to Login(Jobs(...)), not to Login(Denied).
The byte following the three-byte marker is 5, the Login message tag.
See shellguard-protocol/src/protocol.rs, Msg::magic, and docs/PROTOCOL.md.
A refusal carries neither a job identifier nor an explanation. -/
def encode (q : Query) (answer : Option Summary) : Bytes :=
  match answer with
  | none => [0x53, 0x47, 0x05, 5] ++ q.attempt.bytes ++ [1]
  | some s => [0x53, 0x47, 0x4b, 5] ++ q.attempt.bytes ++ [6, 7] ++ q.job.bytes ++ [tag s]

theorem wire_lengths (q : Query) (s : Summary) :
    (encode q none).length = 21 ∧ (encode q (some s)).length = 39 := by
  simp [encode, q.attempt.width, q.job.width]

/-- A receipt belongs to the exact original exchange. The complete operation
below carries the same grant and query from admission to every delivery. -/
def snapshot (g : Grant) (q : Query) (atQuery : Sample) (p : Phase) : Option Summary :=
  if live g q atQuery then some (summary atQuery.elapsed p) else none

/-- A retry rechecks authority, but does not recompute the old snapshot
from the current phase. No command state is needed to resolve a receipt. -/
def deliver (g : Grant) (q : Query) (now : Sample) (receipt : Option Summary) :
    Option Summary :=
  if live g q now then receipt else none

/-- At any delivery, the only permitted answer is the original snapshot
if both checks succeed, or a uniform denial otherwise. -/
theorem disclosure_iff (g : Grant) (q : Query) (a d : Sample) (p : Phase) (s : Summary) :
    deliver g q d (snapshot g q a p) = some s ↔
      allowed g q a ∧ allowed g q d ∧ summary a.elapsed p = s := by
  rw [← live_iff, ← live_iff]
  by_cases ha : live g q a = true <;> by_cases hd : live g q d = true <;>
    simp [deliver, snapshot, ha, hd]

theorem revoked_denies (g : Grant) (q : Query) (d : Sample) (receipt : Option Summary)
    (h : d.revoked = true) : deliver g q d receipt = none := by
  simp [deliver, live, h]

theorem expired_denies (g : Grant) (q : Query) (d : Sample) (receipt : Option Summary)
    (h : g.claimed + g.lifetime ≤ d.elapsed) : deliver g q d receipt = none := by
  have hn : ¬ allowed g q d := by unfold allowed; omega
  simp [deliver, live_iff, hn]

/-- A signed status request is not permission to keep polling after the
original certificate has expired, even if the monotonic lease is longer. -/
theorem certificate_expired_denies (g : Grant) (q : Query) (d : Sample)
    (receipt : Option Summary) (h : q.validUntil ≤ d.unix) :
    deliver g q d receipt = none := by
  have hn : ¬ allowed g q d := by unfold allowed; omega
  simp [deliver, live_iff, hn]

/-! ## Two runs, one public transcript

An exchange contains one authenticated request, then any number of delivery
attempts (including lost replies and retries). All deliveries refer to the
original request. A fresh signed query starts another exchange. The caller
supplies the samples; the proof permits even arbitrary clock sequences.
The host must report revocation truthfully and permanently once it happens.
-/

structure Exchange where
  query : Query
  admission : Sample
  deliveries : List Sample

/-- Only the result of admission is cached. One list element is one
attempted reply, including denials. Transport loss is not modeled. -/
def replies (g : Grant) (p : Phase) (x : Exchange) : List Bytes :=
  let receipt := snapshot g x.query x.admission p
  x.deliveries.map fun d => encode x.query (deliver g x.query d receipt)

/-- A transcript keeps the exchange boundaries as well as packet order. -/
abbrev Transcript := List (List Bytes)

/-- This is the reader's transition, projected onto the owner state and
the reader's observed messages. Readers cannot advance the owner machine.
Separate reader receipts are local to each exchange. -/
def run (g : Grant) (p : Phase) : List Exchange → Phase × Transcript
  | [] => (p, [])
  | x :: xs =>
    let rest := run g p xs
    (rest.1, replies g p x :: rest.2)

/-- Different tokens, byte strings, and upload progress are all hidden.
Requiring the same deadline is sufficient, even if a trace crosses it. -/
theorem reader_noninterference (g : Grant) (deadline : Nat) (left right : Plan)
    (xs : List Exchange) :
    (run g (.staging deadline left) xs).2 =
    (run g (.staging deadline right) xs).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    -- Replace the tail using the induction hypothesis. For the head,
    -- neither the admission check nor the summary uses the private plan.
    simp only [run, ih]
    rfl

/-! ## Interleaving private updates

While the command remains in staging, the owner can make progress between
reader exchanges. Overapproximate uploads by allowing *any* new private plan.
This includes all legal uploads, but does not certify that an upload was
legal. The original public deadline stays fixed. Dispatch and cancellation
are observable changes, so they are outside this particular equivalence.
-/

inductive Event where
  | progress (plan : Plan)
  | observe (x : Exchange)

def publicQueries : List Event → List Exchange
  | [] => []
  | .progress _ :: es => publicQueries es
  | .observe x :: es => x :: publicQueries es

def replay (g : Grant) (deadline : Nat) (p : Plan) : List Event → Transcript
  | [] => []
  | .progress next :: es => replay g deadline next es
  | .observe x :: es => replies g (.staging deadline p) x :: replay g deadline p es

/-- Erase all private updates and use an empty reservation as the canonical
representative. The induction hypothesis must allow the next plan to change. -/
theorem erase_progress (g : Grant) (deadline : Nat) (p : Plan) (es : List Event) :
    replay g deadline p es =
      (run g (.staging deadline .reserved) (publicQueries es)).2 := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | progress next => exact ih next
    | observe x =>
      simp only [replay, publicQueries, run, ih]
      rfl

/-- Two histories can differ even in the number and positions of uploads.
Only the ordered public queries and their sampled facts must agree. -/
theorem history_noninterference (g : Grant) (deadline : Nat) (left right : Plan)
    (xs ys : List Event) (same : publicQueries xs = publicQueries ys) :
    replay g deadline left xs = replay g deadline right ys := by
  rw [erase_progress, erase_progress, same]

/-! ## A target for an independent implementation

The previous proof is about a particular executable machine. We can also
state a contract for a different implementation. This contract contains
no call to live, snapshot, deliver, replies, run, or the Rust guard. It says
which bytes may be observed for each pair of timestamps, not how to cache
or compute them. In particular, the label is frozen at admission.
-/

instance (g : Grant) (q : Query) (t : Sample) : Decidable (allowed g q t) := by
  unfold allowed
  infer_instance

def expected (g : Grant) (p : Phase) (x : Exchange) (d : Sample) : Bytes :=
  if allowed g x.query x.admission ∧ allowed g x.query d then
    encode x.query (some (summary x.admission.elapsed p))
  else
    encode x.query none

def Refines (g : Grant) (p : Phase) (xs : List Exchange)
    (observed : Phase × Transcript) : Prop :=
  observed.1 = p ∧
  observed.2 = xs.map (fun x => x.deliveries.map (expected g p x))

theorem replies_refine (g : Grant) (p : Phase) (x : Exchange) :
    replies g p x = x.deliveries.map (expected g p x) := by
  unfold replies
  apply List.map_congr_left
  intro d _
  by_cases a : allowed g x.query x.admission <;> by_cases b : allowed g x.query d <;>
    simp [expected, snapshot, deliver, live_iff, a, b]

theorem run_refines (g : Grant) (p : Phase) (xs : List Exchange) :
    Refines g p xs (run g p xs) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    refine ⟨ih.1, ?_⟩
    simp only [run, List.map_cons, replies_refine, ih.2]

/-- A second way to check a compiler: its projected packets for interleaved
histories should match this specification after erasing private progress. -/
theorem history_refines (g : Grant) (deadline : Nat) (p : Plan) (es : List Event) :
    replay g deadline p es = (publicQueries es).map (fun x =>
      x.deliveries.map (expected g (.staging deadline .reserved) x)) := by
  rw [erase_progress]
  exact (run_refines g (.staging deadline .reserved) (publicQueries es)).2

/-- The two observations can come from *any* implementation. For example,
a future verified compiler can supply the two refinement hypotheses.
The only premise about phases is agreement on the information the reader
is entitled to see at each authorized admission. Denials reveal no phase. -/
theorem any_refining_pair (g : Grant) (left right : Phase) (xs : List Exchange)
    (outL outR : Phase × Transcript)
    (hl : Refines g left xs outL) (hr : Refines g right xs outR)
    (low : ∀ x ∈ xs, allowed g x.query x.admission →
      summary x.admission.elapsed left = summary x.admission.elapsed right) :
    outL.2 = outR.2 := by
  rw [hl.2, hr.2]
  apply List.map_congr_left
  intro x hx
  apply List.map_congr_left
  intro d _
  by_cases a : allowed g x.query x.admission
  · simp only [expected, low x hx a]
  · simp [expected, a]

/-! ## The owner's independent observation

Start is a fresh authenticated owner request. A successful decision spends
the token before the command is sent to a worker. A retry may confirm that
decision, but cannot take the arguments a second time.
-/

inductive Decision where
  | dispatch (argv : Bytes)
  | known
  | unavailable
  deriving DecidableEq, Repr

def start (job requested token : Id) (now : Nat) (p : Phase) : Phase × Decision :=
  if requested ≠ job then (p, .unavailable) else
  match p with
  | .staging deadline (.ready argv expected) =>
    if now < deadline ∧ token = expected then
      (.spent expected false, .dispatch argv)
    else (p, .unavailable)
  | .spent original _ =>
    if token = original then (p, .known) else (p, .unavailable)
  | _ => (p, .unavailable)

theorem reader_frame (g : Grant) (p : Phase) (xs : List Exchange) :
    (run g p xs).1 = p := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Compare with and without the reader *within one history*, keeping
the owner's time fixed. Compare both the effect and the next owner state. -/
theorem owner_preservation (g : Grant) (p : Phase) (xs : List Exchange)
    (job token : Id) (now : Nat) :
    start g.job job token now (run g p xs).1 = start g.job job token now p := by
  rw [reader_frame]

/-- A rejected request cannot consume or replace the staged plan. -/
theorem rejected_preserves (job requested token expected : Id) (now deadline : Nat)
    (argv : Bytes) (bad : requested ≠ job ∨ deadline ≤ now ∨ token ≠ expected) :
    let p := Phase.staging deadline (.ready argv expected)
    start job requested token now p = (p, .unavailable) := by
  simp only [start]
  split
  · rfl
  · split
    · grind
    · rfl

/-- A positive result rules out a vacuous model that always denies.
Exact argv is returned once; an exact retry remains Known even after expiry. -/
theorem exact_start_once (g : Grant) (xs : List Exchange) (argv : Bytes)
    (token : Id) (now deadline later : Nat) (h : now < deadline) :
    let p := Phase.staging deadline (.ready argv token)
    let first := start g.job g.job token now (run g p xs).1
    first = (.spent token false, .dispatch argv) ∧
      start g.job g.job token later first.1 = (first.1, .known) := by
  simp [reader_frame, start, h]

/-- No later request, including one with a *different* job or token,
can dispatch a spent plan. The phase stays spent on both branches. -/
theorem spent_stays_spent (job requested original token : Id) (now : Nat)
    (complete : Bool) :
    let p := Phase.spent original complete
    let result := start job requested token now p
    result.1 = p ∧ (result.2 = .known ∨ result.2 = .unavailable) := by
  simp only [start]
  split
  · exact ⟨rfl, Or.inr rfl⟩
  · split
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩

/-! ## Concrete checks

Use the public test-vector identifiers, with arbitrary synthetic payloads.
The command expires at elapsed tick 20, the grant at elapsed tick 40,
and the reader certificate at Unix time 500. A retry reuses its snapshot.
-/

namespace Examples

def ident (b : UInt8) : Id := ⟨List.replicate 16 b, by simp⟩
def grant : Grant := ⟨ident 0x55, ident 0x22, 1, 2, 10, 30⟩
def query : Query := ⟨ident 0x11, ident 0x22, 2, 100, 500⟩
def sample (tick : Nat) : Sample := ⟨ident 0x55, tick, 250, true, false⟩

def pendingBytes : Bytes :=
  [0x53, 0x47, 0x4b, 0x05] ++ List.replicate 16 0x11 ++
  [0x06, 0x07] ++ List.replicate 16 0x22 ++ [0x00]

def deniedBytes : Bytes :=
  [0x53, 0x47, 0x05, 0x05] ++ List.replicate 16 0x11 ++ [0x01]

def staged : Phase := .staging 20 (.ready [0x78, 0] (ident 0x33))

-- A retry after the command deadline still returns the original Pending.
-- At grant expiry the answer is Denied. A fresh query at 20 is Cancelled.
example : replies grant staged ⟨query, sample 10, [sample 10, sample 20, sample 40]⟩ =
    [pendingBytes, pendingBytes, deniedBytes] := by decide

example : snapshot grant query (sample 20) staged = some .cancelled := by decide

example : replies grant staged
    ⟨query, sample 10, [{ sample 11 with revoked := true }]⟩ = [deniedBytes] := by decide

example : replies grant staged
    ⟨query, sample 10, [{ sample 11 with unix := 500 }]⟩ = [deniedBytes] := by decide

-- A pre-claim query must not become authorized just by waiting for delivery.
example : replies grant staged ⟨query, sample 9, [sample 11]⟩ = [deniedBytes] := by decide

-- An unauthorized subject and a missing job receive the same denial.
example : replies grant staged ⟨{ query with subject := 3 }, sample 10, [sample 11]⟩ =
    [deniedBytes] := by decide
example : replies grant staged ⟨{ query with job := ident 0xaa }, sample 10, [sample 11]⟩ =
    [deniedBytes] := by decide

-- A control: the two private inputs really do have different consequences
-- for the owner. A reader cannot tell them apart, even on the wire.
def other : Phase := .staging 20 (.ready [0x79, 0] (ident 0x44))

-- Three synthetic histories, not a transcription of production logs.
-- All three must emit exactly the published Pending frame.
def probe : Event := .observe ⟨query, sample 10, [sample 11]⟩

example :
    let ask := replay grant 20 .reserved
    ask [probe] = [[pendingBytes]] ∧
    ask [.progress (.uploading [0x78]), .progress (.ready [0x78, 0] (ident 0x33)),
      probe] = [[pendingBytes]] ∧
    ask [.progress (.ready [0x79, 0] (ident 0x44)), probe] = [[pendingBytes]] := by
  decide

example : (start grant.job query.job (ident 0x33) 11 staged).2 = .dispatch [0x78, 0] ∧
          (start grant.job query.job (ident 0x33) 11 other).2 = .unavailable ∧
          (start grant.job query.job (ident 0x44) 11 other).2 = .dispatch [0x79, 0] := by
  decide

end Examples

-- Ask Lean to report the trust boundary of the main theorems.
#print axioms run_refines
#print axioms any_refining_pair
#print axioms reader_noninterference
#print axioms history_noninterference
#print axioms owner_preservation
#print axioms exact_start_once

end ShellGuard
