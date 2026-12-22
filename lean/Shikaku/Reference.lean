import Std

/-!
# ShellGuard's restricted status reader

What if a reader asks about a pending command at tick 10 and loses the
reply? At tick 20 the command has expired. A retry can still
receive the earlier Pending answer, while a new request sees Cancelled.
At tick 40 the reader grant expires too, so even the retry is denied.
See `Examples` below for the exact bytes.

There are three separate questions here. `allowed` asks whether the reader
may learn anything at a given instant. `summary` says what may be revealed.
`disclosure_iff` ties the two instants together, admission and delivery.
The [Shikaku policy](../../examples/status.shk) answers the first question.
[Status.lean](Status.lean) proves that plugging it into a modeled host
reproduces these answers. See the [host contract](../../docs/DESIGN.md#shellguard-bindings)
for the slot assignments.

This file deliberately imports only Std. From `lean/` run
`lean Shikaku/Reference.lean` to check the specification independently.
It models the experimental command protocol in iqlusioninc/shellguard,
commit 022e7572. See that repository's docs/PROTOCOL.md, "Restricted
status query", "Staging and dispatch", and "Jobs test vectors".

We start after authentication, with a single claimed command in a fixed
window. The host supplies two clocks and whether the original authenticated
exchange is still valid. We model the bytes before transport encryption.
Signature checks, routing, the OS, timing, and the Rust implementation are
outside this proof. A dispatch decision is not evidence that a process ran.

`reader_noninterference` compares the bytes visible to a reader when the
owner's private plan changes. `history_noninterference` allows uploads
between queries. In the other direction, `owner_preservation` asks whether
reading status changes what the owner can do next.
-/

namespace ShellGuard

/-- Protocol bytes in transmission order, before transport encryption. -/
abbrev Bytes := List UInt8

/-- A raw protocol identifier, exactly 16 bytes. -/
structure Id where
  bytes : Bytes
  width : bytes.length = 16
  deriving DecidableEq, Repr

/-- A fixed grant for a reader distinct from the job owner, enforced by
`allowed`. `claimed` and `lifetime` use elapsed ticks in the same window.
There is no replacement within a window. -/
structure Grant where
  window : Id
  job : Id
  owner : Nat
  reader : Nat
  claimed : Nat
  lifetime : Nat

/-- The signed request and the original certificate's interval in Unix
seconds. `attempt` identifies the exchange in the reply, while `job` and
`subject` must match the grant. -/
structure Query where
  attempt : Id
  job : Id
  subject : Nat
  validFrom : Nat
  validUntil : Nat

/-- Host observations at one instant. `elapsed` comes from a monotonic
clock, `unix` from a wall clock in seconds. The host supplies `bound`
after checking the original exchange, including cache validity, and
reports revocation separately. These are assumptions about inputs. -/
structure Sample where
  window : Id
  elapsed : Nat
  unix : Nat
  bound : Bool
  revoked : Bool

/-- Authorization as a proposition (`Prop`). Read `∧` as "and". Every
clause must hold together, so each clock must be inside its own interval.
Both right endpoints are excluded. A retry leaves `g.claimed` unchanged
and therefore cannot extend the grant. -/
def allowed (g : Grant) (q : Query) (t : Sample) : Prop :=
  t.bound = true ∧ t.revoked = false ∧ g.reader ≠ g.owner ∧
  q.subject = g.reader ∧ q.job = g.job ∧ t.window = g.window ∧
  q.validFrom ≤ t.unix ∧ t.unix < q.validUntil ∧
  g.claimed ≤ t.elapsed ∧ t.elapsed < g.claimed + g.lifetime

/-- Executable Boolean check. `decide` converts individual comparisons into
Booleans. We can compare elapsed age with lifetime once we check the lower
bound. Natural subtraction alone gives age zero even before the claim. -/
def live (g : Grant) (q : Query) (t : Sample) : Bool :=
  t.bound && !t.revoked && decide (g.reader ≠ g.owner) &&
  decide (q.subject = g.reader) && decide (q.job = g.job) &&
  decide (t.window = g.window) && decide (q.validFrom ≤ t.unix) &&
  decide (t.unix < q.validUntil) && decide (g.claimed ≤ t.elapsed) &&
  decide (t.elapsed - g.claimed < g.lifetime)

/-- Both directions matter. Every success satisfies the policy, and every
permitted sample passes the check. -/
theorem live_iff (g : Grant) (q : Query) (t : Sample) :
    live g q t = true ↔ allowed g q t := by
  -- With claimed <= elapsed, adding claimed back to the age recovers
  -- elapsed. Otherwise both conjunctions are false. Have omega verify
  -- this equivalence locally to keep the oracle independent of the VM.
  have age : (g.claimed ≤ t.elapsed ∧ t.elapsed - g.claimed < g.lifetime) ↔
      (g.claimed ≤ t.elapsed ∧ t.elapsed < g.claimed + g.lifetime) := by
    omega

  -- Translate the Boolean tests into propositions and regroup the
  -- conjunctions until the last two clauses match the age lemma.
  simp only [live, allowed, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, and_assoc, age]

/-- All three upload states are private. Only a ready plan can be started. -/
inductive Plan where
  | reserved
  | uploading (partialArgs : Bytes)
  | ready (argv : Bytes) (token : Id)
  deriving DecidableEq, Repr

/-- Owner state. A staged command carries a deadline in elapsed ticks and
a private plan. Once spent, it retains the token for retries and a bit
recording completion. No arguments remain available for a second start. -/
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

/-- Project owner state to the public label at the admission tick `now`.
Ignoring the whole staged plan means that upload progress cannot change
the answer. Reaching the deadline can change it without mutating `Phase`.
The spent token is hidden even when completion becomes public. -/
def summary (now : Nat) : Phase → Summary
  | .staging deadline _ => if now < deadline then .pending else .cancelled
  | .spent _ false => .dispatchPossible
  | .spent _ true => .complete
  | .cancelled => .cancelled
  | .retired => .retired

/-- The last byte of a successful reply identifies its public label. -/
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

/-- A refusal has a four-byte prefix, a 16-byte attempt ID, and one tag.
A success has the same prefix length and attempt ID, then two tags, a
16-byte job ID, and the summary tag. The ID width proofs fix both sizes. -/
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
  -- Rewrite both permissions backwards into executable tests. Consider
  -- the four combinations. Only when both tests pass can we get some s,
  -- and its label comes from a, even if d crosses the command deadline.
  rw [← live_iff, ← live_iff]
  by_cases ha : live g q a = true <;> by_cases hd : live g q d = true <;>
    simp [deliver, snapshot, ha, hd]

/-- Even a valid cached receipt is withheld as soon as the host reports
revocation. This follows directly from the revoked bit in `live`. -/
theorem revoked_denies (g : Grant) (q : Query) (d : Sample) (receipt : Option Summary)
    (h : d.revoked = true) : deliver g q d receipt = none := by
  simp [deliver, live, h]

/-- At or past the grant's endpoint, `allowed` would contradict the elapsed
time bound. By `live_iff` this rules out delivery for every receipt. -/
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
supplies the samples. The proof permits even arbitrary clock sequences.
The host must report revocation truthfully and permanently once it happens.
-/

/-- Keep one admission sample and a separate sample for each attempted
delivery. An empty delivery list models no reply attempts. -/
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

/-- Noninterference means changing a private input leaves the public
observation unchanged. Fix the grant, deadline, and exchanges (including
both clocks). Run twice with arbitrary plans and compare the second
component, `.2`, containing all reply bytes. The first component still
contains the private plan and can differ. -/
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

/-- One step in a staging history, either an owner update or a complete
reader exchange. This model interleaves events between exchanges. -/
inductive Event where
  | progress (plan : Plan)
  | observe (x : Exchange)

/-- Keep every exchange in order and forget where uploads occurred. -/
def publicQueries : List Event → List Exchange
  | [] => []
  | .progress _ :: es => publicQueries es
  | .observe x :: es => x :: publicQueries es

/-- Start with plan `p`. Progress changes the plan without emitting bytes.
An observation emits one list of replies without changing the plan. -/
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
    -- The tail starts with next. Generalizing p above allows this
    -- substitution even when next has nothing in common with p.
    | progress next => exact ih next

    -- For an observation the tail starts with p. After rewriting that
    -- tail, the current replies coincide by computation (rfl) because
    -- summary ignores the plan in both staging states.
    | observe x =>
      simp only [replay, publicQueries, run, ih]
      rfl

/-- Two histories can differ even in the number and positions of uploads.
Only the ordered public queries and their sampled facts must agree. -/
theorem history_noninterference (g : Grant) (deadline : Nat) (left right : Plan)
    (xs ys : List Event) (same : publicQueries xs = publicQueries ys) :
    replay g deadline left xs = replay g deadline right ys := by
  -- Reduce each history to a reservation with no uploads. The hypothesis
  -- same now identifies the only inputs to run that could still differ.
  rw [erase_progress, erase_progress, same]

/-! ## A target for an independent implementation

The previous proof is about a particular executable machine. We can also
state a contract for a different implementation. This contract contains
no call to live, snapshot, deliver, replies, run, or the Rust guard. It says
which bytes may be observed for each pair of timestamps, not how to cache
or compute them. In particular, the label is frozen at admission.
-/

-- Branch directly on the policy in expected. Lean can decide each of
-- its comparisons, so it can also decide their conjunction without live.
instance (g : Grant) (q : Query) (t : Sample) : Decidable (allowed g q t) := by
  unfold allowed
  infer_instance

/-- Specify a single reply directly from the two permissions. Even an
authorized delivery at `d` can reveal only the label at admission. -/
def expected (g : Grant) (p : Phase) (x : Exchange) (d : Sample) : Bytes :=
  if allowed g x.query x.admission ∧ allowed g x.query d then
    encode x.query (some (summary x.admission.elapsed p))
  else
    encode x.query none

/-- An implementation meets this contract if its final owner state is
unchanged and every byte agrees with `expected`. Nested maps preserve
order and multiplicity, including exchanges with no deliveries. -/
def Refines (g : Grant) (p : Phase) (xs : List Exchange)
    (observed : Phase × Transcript) : Prop :=
  observed.1 = p ∧
  observed.2 = xs.map (fun x => x.deliveries.map (expected g p x))

/-- The receipt implementation realizes the direct rule for one exchange. -/
theorem replies_refine (g : Grant) (p : Phase) (x : Exchange) :
    replies g p x = x.deliveries.map (expected g p x) := by
  -- Both sides map over the same deliveries. It suffices to compare
  -- what they do to one arbitrary delivery sample d in that list.
  unfold replies
  apply List.map_congr_left
  intro d _

  -- If either check fails, both sides encode a refusal. If both pass,
  -- the cached label equals the one computed from the admission sample.
  by_cases a : allowed g x.query x.admission <;> by_cases b : allowed g x.query d <;>
    simp [expected, snapshot, deliver, live_iff, a, b]

/-- Lift the single-exchange result to every list of exchanges. The
induction hypothesis carries both clauses of `Refines` for the tail. -/
theorem run_refines (g : Grant) (p : Phase) (xs : List Exchange) :
    Refines g p xs (run g p xs) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    -- The tail already returns the right owner state (ih.1). Prepend
    -- the current replies to its correct transcript (ih.2).
    refine ⟨ih.1, ?_⟩
    simp only [run, List.map_cons, replies_refine, ih.2]

/-- Erase private progress, then take the transcript clause of `run_refines`.
This gives an expected byte sequence even for interleaved histories. -/
theorem history_refines (g : Grant) (deadline : Nat) (p : Plan) (es : List Event) :
    replay g deadline p es = (publicQueries es).map (fun x =>
      x.deliveries.map (expected g (.staging deadline .reserved) x)) := by
  rw [erase_progress]
  exact (run_refines g (.staging deadline .reserved) (publicQueries es)).2

/-- The two observations can come from *any* implementations. For example,
[Status.lean](Status.lean) supplies the two refinement hypotheses.
The only premise about phases is agreement on the information the reader
is entitled to see at each authorized admission. Denials reveal no phase. -/
theorem any_refining_pair (g : Grant) (left right : Phase) (xs : List Exchange)
    (outL outR : Phase × Transcript)
    (hl : Refines g left xs outL) (hr : Refines g right xs outR)
    (low : ∀ x ∈ xs, allowed g x.query x.admission →
      summary x.admission.elapsed left = summary x.admission.elapsed right) :
    outL.2 = outR.2 := by
  -- The two contracts replace both transcripts with maps of expected.
  -- Compare one exchange x, then one delivery d. Keep the membership
  -- proof hx because low only promises agreement for exchanges in xs.
  rw [hl.2, hr.2]
  apply List.map_congr_left
  intro x hx
  apply List.map_congr_left
  intro d _

  -- On authorized admission, low equates the only phase-dependent part
  -- of the packet. Otherwise both implementations must refuse, whatever
  -- their summaries would have been.
  by_cases a : allowed g x.query x.admission
  · simp only [expected, low x hx a]
  · simp [expected, a]

/-! ## The owner's independent observation

Start is a fresh authenticated owner request. A successful decision spends
the token before the command is sent to a worker. A retry may confirm that
decision, but cannot take the arguments a second time.
-/

/-- Only `dispatch` carries arguments. `known` acknowledges an earlier
decision without giving the caller another copy to dispatch. -/
inductive Decision where
  | dispatch (argv : Bytes)
  | known
  | unavailable
  deriving DecidableEq, Repr

/-- Return the next owner state and the effect permitted at elapsed tick
`now`. A fresh start needs a matching job and token before the deadline.
A retry of a spent request can still be recognized after the deadline. -/
def start (job requested token : Id) (now : Nat) (p : Phase) : Phase × Decision :=
  if requested ≠ job then (p, .unavailable) else
  match p with
  -- Spent remembers enough to recognize a retry. Returning it together
  -- with dispatch removes argv from the state available to a later start.
  | .staging deadline (.ready argv expected) =>
    if now < deadline ∧ token = expected then
      (.spent expected false, .dispatch argv)
    else (p, .unavailable)

  | .spent original _ =>
    if token = original then (p, .known) else (p, .unavailable)
  | _ => (p, .unavailable)

/-- Project away every reader reply. Each recursive call to `run` passes
the same owner state to the tail, so the empty list returns that state. -/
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
  -- Split on the job match and then on the time and token check. The
  -- only dispatch branch contradicts at least one premise in bad.
  simp only [start]
  split
  · rfl
  · split
    · grind
    · rfl

/-- A positive result rules out a model that always denies. After removing
the reader steps with `reader_frame`, the first request matches in time.
It returns the exact arguments once. An exact retry remains `known`
even after expiry. -/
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
  -- A job mismatch or a token mismatch selects the right alternative
  -- (unavailable). Only matching both selects the left one (known).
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

-- Repeat one byte to make each 16-byte identifier easy to spot in the
-- packet. Keep the wall clock inside the certificate interval by default
-- so changing only tick isolates the grant and command deadlines.
def ident (b : UInt8) : Id := ⟨List.replicate 16 b, by simp⟩
def grant : Grant := ⟨ident 0x55, ident 0x22, 1, 2, 10, 30⟩
def query : Query := ⟨ident 0x11, ident 0x22, 2, 100, 500⟩
def sample (tick : Nat) : Sample := ⟨ident 0x55, tick, 250, true, false⟩

-- Handwritten frames pin the markers and field order independently of
-- encode. The job ID (sixteen 0x22 bytes) appears only in the success.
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

-- At tick 11 both elapsed-time checks still pass. Either revocation or
-- reaching the certificate's Unix endpoint suffices to block the reply.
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

-- Change both the command and its token. The reader cannot tell these
-- inputs apart, even on the wire, but the owner can.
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

-- With the same token, the owner can start only the matching plan.
-- Using the second plan's token reveals its different arguments.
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
