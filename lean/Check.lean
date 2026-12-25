import Shikaku

/-!
# Text compiler checks and cross-language vectors

Does the file you compiled actually contain the bytes that Lean proved
correct? `checkSurface` compiles [status.shk](../examples/status.shk) and
[status.core.shk](../examples/status.core.shk) and compares both results
with the literal in [Status.lean](Shikaku/Status.lean). `--binaries` also
reads back the files written by the [command line driver](Main.lean).

`checkCaveat` compares [caveat.shk](../examples/caveat.shk) with
[`CaveatExample.bytes`](Shikaku/Caveat.lean). The [Rust host test](../rust/tests/caveat.rs)
reads the emitted caveat file in CI and tests recognition and execution.

`checkGenerics` checks [lease.shk](../examples/lease.shk) against ten
handwritten bytes and rejects ill-typed variants with the same layout.

`checkQuota` compares the [sum comparison](../examples/quota.shk) and
its explicit window spelling with the [proved bytes](Shikaku/Quota.lean).

`checkWords` compares the [upload policy](../examples/upload.shk) with
its core expression and exercises both encodings of word literals.

What should those bytes do on a real input? Find `cert-end` in
[status.txt](../rust/tests/fixtures/status.txt). The clock reads 500 Unix
seconds, exactly the exclusive end of the certificate. The expected
`false` comes from [`ShellGuard.allowed`](Shikaku/Reference.lean).
The [Rust test](../rust/tests/status.rs) reads the row and checks both
the interpreter and the generated function against that answer.

These are executable examples. See the [audit guide](../docs/AUDIT.md#make-the-proof-fail)
for changes caught by the checks here and changes caught by proofs.
-/

set_option autoImplicit false

open Shikaku ShellGuard ShellGuard.Examples

/-- Keep a compiler error visible when a positive example fails. -/
private def requireOk (source : String) : IO (List UInt8) := do
  match compileSource source with
  | .error e => throw <| IO.userError e
  | .ok bytes => return bytes

/-- Negative tests require rejection, independently of diagnostic wording. -/
private def reject (source : String) : IO Unit := do
  if let .ok _ := compileSource source then
    throw <| IO.userError s!"unexpectedly compiled: {source.take 70}"

/-- Wrap `true` in `count` copies of a prefix, closing each parenthesis.
Choosing `(not ` or `(and true ` lets us stress different limits. -/
private def nested (op : String) (count : Nat) : String :=
  String.join (List.replicate count op) ++ "true" ++ String.ofList (List.replicate count ')')

/-- Exercise the [core grammar](../docs/GRAMMAR.md#core-expressions)
and the exact points where the format limits start rejecting programs. -/
private def checkFrontend : IO Unit := do
  -- Invalid tokens, bad arity, and mismatched operands must fail.
  -- A lone word or identifier is well typed as a value but cannot
  -- answer a yes-or-no question at the root of a policy.
  for bad in ["", "; comment", "true false", "flag:256", "flag:", "flag:01",
              "word:0", "id:0", "(and true)", "(and true false true)", "(not true",
              "((not true))", "(or true word:1)", "(lt id:0 id:1)", "(eq.id word:0 id:0)",
              "(within word:0 word:1)", "(not const:1)", "true)", "(call true)", "flag:１"] do
    reject bad

  -- Check ordering, comments, and the encodings absent from the status policy.
  let small ← requireOk "(or false; ignored\r\n(and true(lt const:1\tword:255)))"
  unless small == [83, 72, 75, 1, 0, 0, 0, 1, 4, 1, 2, 255, 10, 0, 6, 0, 7, 0] do
    throw <| IO.userError "incorrect literal, connective, or comparison encoding"

  -- The five ASCII bytes in `true;` plus 65,531 comment bytes reach
  -- the source limit without changing the one-instruction program.
  let maxText := "true;" ++ String.ofList (List.replicate 65531 'x')
  discard <| requireOk maxText
  reject (maxText ++ "x")

  -- One literal plus 1,023 negations fills the instruction budget.
  -- Each negation replaces its argument, so the peak depth stays one.
  discard <| requireOk (nested "(not " 1023)
  reject (nested "(not " 1024)

  -- A right-nested AND keeps each left operand live until the innermost
  -- literal arrives. That makes 31 pending operands plus one, or 32 slots.
  discard <| requireOk (nested "(and true " 31)
  reject (nested "(and true " 32)

/-- Check named syntax against independently written core expressions.
Matching bytes tests slot choices and evaluation order as well as the
shape of the parsed predicate. See [calls and layout](../docs/TYPES.md#calls-layout-and-erasure). -/
private def checkSurface : IO (List UInt8) := do
  -- Reuse one helper with different actual parameters. The inner 'a'
  -- deliberately shadows the entry's 'a'. Neither declaration order nor
  -- first use determines which input table slot the helper reads.
  let source := "entry both { a.ok = flag:255; b.ok = flag:0; }
    predicate both(a: F, b: F) { require live(b); require !live(a); }
    predicate live(a: F) { require a.ok; }
    struct F { ok: bool, } // end"
  unless (← requireOk source) == (← requireOk "(and flag:0 (not flag:255))") do
    throw <| IO.userError "predicate argument binding changed"

  -- Pin the grouping and the scope of each negation against the core
  -- syntax. The stack holds n pending values before the first of n - 1
  -- right-associated ORs, so 32 alternatives fit and 33 exceed the limit.
  let replaceBody := fun (body : String) => source.replace "live(b); require !live(a)" body
  let choices := replaceBody "!live(a) || b.ok || !live(b)"
  let expected := "(or (not flag:255) (or flag:0 (not flag:0)))"
  unless (← requireOk choices) == (← requireOk expected) do
    throw <| IO.userError "disjunction grouping or negation changed"
  let many := fun (n : Nat) =>
    replaceBody (String.intercalate " || " (List.replicate n "live(a)"))
  discard <| requireOk (many 32)
  reject (many 33)
  for bad in ["|", "| |", "|||", "|| missing(b) ||", "|| both(a, b) ||"] do
    reject (choices.replace "||" bad)
  reject (replaceBody "live(a) ||")

  -- A positive start and an age of at most 60 seconds use a 61-second
  -- half-open interval. Both constants must remain in the program.
  let window := "struct Time(u64);
    struct Report { start: Time, now: Time }
    predicate fresh(r: Report) {
      require 0 < r.start;
      require within(r.start, 61, r.now);
    }
    entry fresh { r.start = word:0; r.now = word:1; }"
  let bounds := "(and (lt const:0 word:0) (within word:0 const:61 word:1))"
  unless (← requireOk window) == (← requireOk bounds) do
    throw <| IO.userError "literal comparison or window changed"
  let upper := window.replace "0 < r.start" "r.start == 255"
  unless (← requireOk upper) ==
      (← requireOk (bounds.replace "lt const:0 word:0" "eq.word word:0 const:255")) do
    throw <| IO.userError "right-hand literal changed"
  for bad in ["00", "18446744073709551616", "-1", "1x"] do
    reject (upper.replace "255" bad)
    reject (window.replace "61" bad)
  reject (window.replace "now: Time" "now: u64")
  reject (replaceBody "live(a) || b.ok == 0")
  let withId := (window.replace "now: Time" "now: id").replace "word:1" "id:1"
  reject (withId.replace "within(r.start, 61, r.now)" "r.now == 1")

  -- Mutate a known-good module, so an unrelated syntax error in a
  -- shared wrapper cannot make a whole group of negative tests pass.
  for (before, after) in [
      ("a.ok = flag:255;", ""), ("flag:255", "flag:256"), ("flag:255", "flag:00"),
      ("flag:255", "word:0"), ("flag:255", "flag:0"), ("b.ok =", "a.ok ="),
      ("entry both", "entry missing"), ("b: F", "a: F"), ("ok: bool", "ok: Missing"),
      ("ok: bool", "ok: bool, ok: bool"), ("live(b)", "live(a, b)"),
      ("live(b)", "missing(b)"), ("live(b)", "live(c)"), ("a.ok;", "b.ok;"),
      ("a.ok;", "a.typo;"), ("a.ok;", "a.ok"), ("require a.ok;", ""),
      ("a.ok;", "live(a);"), ("a.ok;", "both(a, a);"),
      ("struct F", "struct F { x: bool } struct F"),
      ("// end", "entry both {}"), ("// end", "garbage"),
      ("// end", "predicate unused(f: F) { require f.ok; }")] do
    reject (source.replace before after)
  reject (source.replace "live(a: F)" "live(a: Other)" ++ "\nstruct Other { ok: bool }")

  -- Acyclic doubling can still expand exponentially. A nine-level tree
  -- uses 512 loads and 511 ANDs. A tenth level exceeds the v0.2 limit.
  let mut defs := "struct F { ok: bool } predicate p0(f: F) { require f.ok; }"
  for i in [:10] do
    let call := s!"require p{i}(f);"
    defs := defs ++ s!" predicate p{i+1}(f: F)" ++ " { " ++ call ++ call ++ " }"
    let moduleText := defs ++ s!" entry p{i+1}" ++ " { f.ok = flag:0; }"
    if i == 8 then
      unless (← requireOk moduleText).length == 4 + 2 * 1023 do
        throw <| IO.userError "incorrect predicate expansion size"
    if i == 9 then reject moduleText

  -- The named file, core expression, and proved literal are
  -- independent inputs. Do not regenerate any of them from another.
  let status ← IO.FS.readFile "../examples/status.shk"
  let core ← requireOk (← IO.FS.readFile "../examples/status.core.shk")
  let code ← requireOk status
  unless core == Status.program do
    throw <| IO.userError "core status bytes differ from the proved program"
  unless code == core do
    throw <| IO.userError "named status bytes differ from the core program"

  -- Check distinctions erased by assembly. Job and window identifiers
  -- share a byte width, and Unix seconds and monotonic ticks both fit
  -- in words. Only the source checker still knows their declared types.
  reject (status.replace "q.job == g.job" "q.job == g.window")
  reject (status.replace "q.job == g.job" "q.job < g.job")
  reject (status.replace "facts.unix <" "facts.elapsed <")
  reject (status.replace "grant.lifetime, facts.elapsed" "grant.lifetime, facts.unix")
  reject (status.replace "grant.reader !=" "grant.reader ! =")
  return code

/-- Check [generic leases](../docs/GENERICS.md) before erasure. The
resource type affects acceptance even though the VM only reads deadlines. -/
private def checkGenerics : IO Unit := do
  let lease ← IO.FS.readFile "../examples/lease.shk"
  let bytes ← requireOk lease
  unless bytes == Lease.program do
    throw <| IO.userError "lease must compare words 0 and 1"

  -- The current caller supplies two JobIds. It cannot justify equality
  -- for an arbitrary T, or unify two independent caller parameters A, B.
  let test := "a.until <= b.until"
  for (before, after) in [
      ("y: Lease<JobId>", "y: Lease<WindowId>"), ("Lease<JobId>", "Lease"),
      ("Lease<JobId>", "Lease<>"), ("Lease<JobId>", "Lease<JobId, JobId>"),
      ("Lease<T> {", "Lease<T,T> {"),
      ("expires_no_later<T>", "expires_no_later<T,U>"), ("resource: T", "resource: T<JobId>"),
      (test, "a.resource == b.resource"), ("x.resource = id:3;", "")] do
    reject (lease.replace before after)
  reject ((lease.replace "predicate check(" "predicate check<T>(").replace "Lease<JobId>" "Lease<T>")
  reject ((lease.replace "expires_no_later(x, y)" "relay(x, y)") ++
    "predicate relay<A,B>(x: Lease<A>, y: Lease<B>) { require expires_no_later(x, y); }")

  -- A concrete field of a nested record may be read at the entry, but
  -- the generic helper cannot assume that every resource has this field.
  let jobs := ((lease.replace "Lease<JobId>" "Lease<Job>").replace
    ".resource =" ".resource.id =") ++ "struct Job { id: JobId }"
  let inspect := jobs.replace "require expires_no_later" "require x.resource.id == y.resource.id;
    require expires_no_later"
  unless (← requireOk inspect) == (← requireOk "(and (eq.id id:3 id:4) (le word:0 word:1))") do
    throw <| IO.userError "wrong nested lease slots"
  reject (jobs.replace test "a.resource.id == b.resource.id")
  reject (jobs.replace "y.resource.id" "x.resource.id")
  reject (jobs.replace "id:4" "id:3")

  -- Compare the concrete schema leaves of all three Proofbuf examples
  -- before unused resources disappear. Unlike the ID itself, a Job
  -- has a nested field, even though both end in the same scalar.
  let principals := (((lease.replace "Lease<JobId>" "Lease<Principal>").replace
    "id:3" "word:3").replace "id:4" "word:4") ++ "struct Principal(u64);"
  for (policy, field, ty) in [(lease, "resource", "JobId"), (jobs, "resource.id", "JobId"),
                             (principals, "resource", "Principal")] do
    let .ok m := Surface.readModule policy | throw <| IO.userError "invalid lease source"
    let some entry := m.predicates.lookup m.entry | throw <| IO.userError "missing lease entry"
    let .ok leaves := Surface.Schema.check m entry | throw <| IO.userError "invalid lease schema"
    let expected := ["x", "y"].flatMap fun root =>
      [((root, field), ty), ((root, "until"), "Timestamp")]
    unless leaves == expected && (← requireOk policy) == Lease.program do
      throw <| IO.userError s!"unexpected lease layout for {ty}"

  -- Tag's parameter is phantom. The callee's T is Tag<T> in the
  -- caller's scope. The two expansions must keep different flag slots,
  -- and the enum payload binder must still read the caller's override.
  let tagged := "struct Tag<T> { ok: bool }
    enum Mode { Check, Override(bool) }
    predicate use<T>(x: Tag<T>, y: Tag<T>, m: Mode) {
      require match m { Mode::Check => x.ok, Mode::Override(v) => v };
    }
    predicate relay<T>(x: Tag<Tag<T>>, m: Mode) { require use(x, x, m); }
    predicate p(a: Tag<Tag<id>>, b: Tag<Tag<u64>>, m: Mode) {
      require relay(a, m);
      require relay(b, m);
    }
    entry p { a.ok = flag:0; b.ok = flag:1; m = flag:2 [Check, Override]; m.Override = flag:3; }"
  let core := "(and (or (and flag:2 flag:0) (and (not flag:2) flag:3))
                    (or (and flag:2 flag:1) (and (not flag:2) flag:3)))"
  unless (← requireOk tagged) == (← requireOk core) do
    throw <| IO.userError "generic call reused another instance's slots"
  reject (tagged.replace "relay(b, m)" "use(a, b, m)")
  reject (tagged.replace "Tag<Tag<u64>>" "Tag<Tag<Mode>>")
  reject (tagged.replace "Override(v) => v" "Override(T) => T")

  -- Check unused declarations too. A growing cycle never repeats a
  -- concrete type, so waiting for an exact instance to recur is unsound.
  for bad in ["struct Bad<T> { next: Bad<Lease<T>> }",
      "struct A { b: B } struct B { a: A }", "struct Bad<T> { x: Unknown<T> }",
      "struct Bad<JobId> { x: JobId }", "struct Bad<T>(id);", "enum Bad<T> { A(T) }"] do
    reject (lease ++ bad)

  -- Each Duo doubles the leaf count, even when only one leaf is read.
  -- Eight levels use all 256 flag slots. At greater depths, give the
  -- leftmost leaf in each subtree a slot, including the one the policy reads.
  -- A 31-level product must fail without enumerating 2^31 leaves.
  let mut paths := ["x"]
  let mut ty := "bool"
  for _ in [:8] do
    paths := paths.flatMap fun p => [p ++ ".l", p ++ ".r"]
    ty := "Duo<" ++ ty ++ ">"
  let tree := fun extra =>
    let t := String.join (List.replicate extra "Duo<") ++ ty ++
      String.join (List.replicate extra ">")
    let branch := String.join (List.replicate extra ".l")
    let slots := String.join (paths.zipIdx.map fun (p, i) => s!"{p}{branch} = flag:{i};")
    let leaf := "x.r.r.r.r.r.r.r.r" ++ branch
    "struct Duo<T> { l: T, r: T } predicate p(x: " ++ t ++
      ") { require " ++ leaf ++ "; } entry p {" ++ slots ++ "}"
  unless (← requireOk (tree 0)) == (← requireOk "flag:255") do
    throw <| IO.userError "wrong last leaf of a full flag table"
  reject (tree 1)
  reject (tree 23)

/-- Exercise the actual text parser as well as the arithmetic identity.
Keep the three slots fixed when changing the spelling of the condition. -/
private def checkQuota : IO Unit := do
  let source ← IO.FS.readFile "../examples/quota.shk"
  let test := "q.used + q.request <= q.limit"
  let body := fun s => source.replace test s
  let expanded := body "q.used <= q.limit; require !crosses_limit(q)" ++
    "predicate crosses_limit(q: Quota) { require within(q.used, q.request, q.limit); }"
  unless (← requireOk expanded) == Quota.windowProgram &&
      (← requireOk (body "q.used+q.request<=q.limit")) == Quota.program do
    throw <| IO.userError "quota differs from the proved byte strings"

  -- Check the order of loads and the polarity independently of the
  -- parser. Swapping a strict comparison complements the inclusive one.
  let forms : List (String × UInt8 × Bool) :=
    [(test, 2, false), ("q.used + q.request < q.limit", 1, false),
     ("q.used + q.request == q.limit", 0, false), ("q.used + q.request != q.limit", 0, true),
     ("q.limit <= q.used + q.request", 1, true), ("q.limit < q.used + q.request", 2, true),
     ("q.limit == q.used + q.request", 0, false), ("q.limit != q.used + q.request", 0, true)]
  for (expression, selector, invert) in forms do
    let cmp := ["sum.eq", "sum.lt", "sum.le"][selector.toNat]!
    let core := s!"({cmp} word:0 word:1 word:2)"
    let bytes ← requireOk (body expression)
    let expected : List UInt8 := [83, 72, 75, 1, 2, 0, 2, 1, 2, 2, 13, selector] ++
      (if invert then [5, 0] else [])
    unless bytes == expected && bytes == (← requireOk (if invert then s!"(not {core})" else core)) do
      throw <| IO.userError s!"unexpected lowering of {expression}"

  for valid in ["255 + 0 == 255", "255 + 1 == 256", "q.used + 0 == q.used",
                "0 < 1 + q.request", "18446744073709551615 < 18446744073709551615 + 1"] do
    let code ← requireOk (body valid)
    unless executeFinite { words := [3, 0] } code 5 == some true do
      throw <| IO.userError s!"incorrect literal sum: {valid}"
  for bad in ["q.used + q.request", "q.used + q.request + q.used <= q.limit",
              test ++ " < q.limit", test ++ " + 1", "q.used + 1 > q.limit",
              "1 < 2", "18446744073709551616 + q.request <= q.limit", "q.used + 01 <= q.limit",
              "q.limit == -1 + q.used", "!" ++ test] do
    reject (body bad)

  -- Keep the slot type correct so rejection tests the arithmetic
  -- operands, not the entry. Even three identical nominal types fail.
  let nominal := "struct Bytes(u64); " ++ source
  for name in ["used", "request", "limit"] do
    reject (nominal.replace (name ++ ": u64") (name ++ ": Bytes"))
  reject (nominal.replace ": u64" ": Bytes")
  reject ((source.replace "request: u64" "request: id").replace "word:1" "id:1")
  reject ((source.replace "limit: u64" "limit: bool").replace "word:2" "flag:0")

  -- A sum requiring 65 bits is false, so its negation is true. The
  -- alternative checks equality at the limit without forming the sum.
  let maximum := UInt64.ofNat (2^64 - 1)
  let wide : FiniteFacts := { words := [maximum, 1, maximum] }
  let negated ← requireOk ((source.replace "entry fits" "entry over") ++
    "predicate over(q: Quota) { require !fits(q); }")
  let either ← requireOk (body (test ++ " || q.used == q.limit"))
  unless executeFinite wide Quota.program 4 == some false &&
      executeFinite wide negated 5 == some true &&
      executeFinite wide either 1024 == some true do
    throw <| IO.userError "a mathematical overflow must be an ordinary false condition"

  -- A true first arm masks the comparison's answer but cannot remove
  -- its loads. A payload binder is a word only inside its own arm.
  let arms := "enum Mode { Skip, Check(u64) }
    struct Q { used: u64, request: u64, limit: u64 }
    predicate p(m: Mode, q: Q) {
      require match m {
        Mode::Skip => 0 <= q.used,
        Mode::Check(n) => q.used + q.request <= q.limit,
      };
    }
    entry p {
      m = flag:0 [Skip, Check]; m.Check = word:3;
      q.used = word:0; q.request = word:1; q.limit = word:2;
    }"
  let bytes ← requireOk arms
  unless executeFinite { wide with flags := [true] } bytes 1024 == some true &&
      executeFinite { wide with flags := [false] } bytes 1024 == some false &&
      executeFinite { flags := [true], words := [0, 0] } bytes 1024 == none do
    throw <| IO.userError "incorrect eager sum comparison in a match"
  let bound ← requireOk (arms.replace test "q.used + n <= q.limit")
  unless executeFinite { wide with flags := [true] } bound 1024 == none &&
      executeFinite { flags := [false], words := [2, 1, 2, 0] } bound 1024 == some true do
    throw <| IO.userError "incorrect sum with payload"
  reject (arms.replace "0 <= q.used" "q.used + n <= q.limit")

/-- A grant and a request are bit sets. Pin both grammars against raw
bytes, then check decisions independently of the encoding. -/
private def checkWords : IO Unit := do
  -- The four tests cost 4, 3, 4, and 3 instructions. Three ANDs
  -- join them, so all decisions require exactly 17 instructions.
  let upload ← requireOk (← IO.FS.readFile "../examples/upload.shk")
  let core := "(and (not (eq.word word:1 const:0))
    (and (bits.contains word:0 word:1)
      (and (not (bits.intersects word:1 const:12)) (le word:2 const:4096))))"
  unless upload == (← requireOk core) &&
      executeFinite { words := [7, 3, 4096] } upload 17 == some true &&
      executeFinite { words := [7, 0, 4096] } upload 17 == some false &&
      executeFinite { words := [1, 3, 4096] } upload 17 == some false &&
      executeFinite { words := [7, 5, 4096] } upload 17 == some false &&
      executeFinite { words := [7, 3, 4097] } upload 17 == some false &&
      executeFinite { words := [7, 3, 4096] } upload 16 == none do
    throw <| IO.userError "incorrect upload decisions, lowering, or budget"

  let policy := fun test =>
    "struct R { grant: u64, request: u64 }
     predicate p(r: R) { require " ++ test ++ "; }
     entry p { r.grant = word:0; r.request = word:1; }"

  -- The first value past the compact range is 256 = 1 * 256 + 0.
  -- Its low byte comes first. All ten bytes cost one instruction.
  let code ← requireOk (policy "r.request <= 256")
  unless code == [83, 72, 75, 1, 2, 1, 14, 0, 0, 1, 0, 0, 0, 0, 0, 0, 11, 0] &&
      code == (← requireOk "(le word:1 const:256)") &&
      executeFinite { words := [0, 256] } code 3 == some true &&
      executeFinite { words := [0, 257] } code 3 == some false &&
      executeFinite { words := [0, 256] } code 2 == none do
    throw <| IO.userError "wrong wide literal, byte order, or budget"
  unless (← requireOk (policy "within(r.grant, 86400, r.request)")) ==
      (← requireOk "(within word:0 const:86400 word:1)") do
    throw <| IO.userError "wrong constant window width"

  -- The grant contains the empty request but never intersects it.
  -- A partial overlap must not suffice for containment in either order.
  let allBits ← requireOk (policy "contains_bits(r.grant, r.request)")
  let anyBit ← requireOk (policy "intersects_bits(r.grant, r.request)")
  unless allBits == [83, 72, 75, 1, 2, 0, 2, 1, 15, 0] &&
      anyBit == [83, 72, 75, 1, 2, 0, 2, 1, 15, 1] &&
      allBits == (← requireOk "(bits.contains word:0 word:1)") &&
      anyBit == (← requireOk "(bits.intersects word:0 word:1)") do
    throw <| IO.userError "wrong bit test selector or argument order"
  let cases : List (UInt64 × UInt64 × Bool × Bool) :=
    [(7, 0, true, false), (7, 3, true, true), (3, 7, false, true),
     (5, 3, false, true), (4, 3, false, false), (0, 0, true, false)]
  for (grant, request, contained, intersects) in cases do
    let facts : FiniteFacts := { words := [grant, request] }
    unless executeFinite facts allBits 3 == some contained &&
        executeFinite facts anyBit 3 == some intersects do
      throw <| IO.userError s!"wrong bit test for grant {grant} and request {request}"

  -- A high-bit mask distinguishes the top bit from every lower bit.
  -- The largest word must keep all 64 bits in both grammars.
  let top ← requireOk (policy "!intersects_bits(r.request, 9223372036854775808)")
  let full ← requireOk (policy "contains_bits(r.grant, 18446744073709551615)")
  let maximum := UInt64.ofNat (2^64 - 1)
  unless top == (← requireOk "(not (bits.intersects word:1 const:9223372036854775808))") &&
      full == (← requireOk "(bits.contains word:0 const:18446744073709551615)") &&
      executeFinite { words := [0, 2^63 - 1] } top 4 == some true &&
      executeFinite { words := [0, 2^63] } top 4 == some false &&
      executeFinite { words := [maximum] } full 3 == some true &&
      executeFinite { words := [maximum - 1] } full 3 == some false do
    throw <| IO.userError "lost a high bit in a mask"

  -- Whole parameters still call a helper. A bare payload is a scalar
  -- inside its own arm, even when neither argument has a field suffix.
  let helper := policy "contains_bits(r)" ++
    "predicate contains_bits(x: R) { require contains_bits(x.grant, x.request); }"
  unless (← requireOk helper) == allBits do
    throw <| IO.userError "a bit test shadowed a user predicate"
  let arm := "enum E { Mask(u64) }
    predicate p(e: E) { require match e { E::Mask(n) => intersects_bits(n, n) }; }
    entry p { e = word:0 [Mask]; e.Mask = word:1; }"
  let code ← requireOk arm
  unless executeFinite { words := [0, 1] } code 1024 == some true &&
      executeFinite { words := [0, 0] } code 1024 == some false do
    throw <| IO.userError "wrong bit test on a match payload"

  -- Changing a source type while keeping the same VM representation
  -- tests the nominal boundary. A wide literal must not widen a slot.
  let masks := policy "contains_bits(r.grant, r.request)"
  for field in ["grant", "request"] do
    reject ("struct Time(u64); " ++ masks.replace (field ++ ": u64") (field ++ ": Time"))
  reject ((masks.replace "grant: u64" "grant: bool").replace "word:0" "flag:0")
  reject ((masks.replace "request: u64" "request: id").replace "word:1" "id:0")
  reject (masks.replace "word:1" "word:256")
  for bad in ["00", "18446744073709551616", "100000000000000000000", "-1"] do
    reject (policy s!"contains_bits(r.grant, {bad})")
    reject s!"(bits.contains word:0 const:{bad})"
  for bad in ["contains_bits(r.grant)", "intersects_bits(1, 2, 3)", "contains_bits(0, n)"] do
    reject (policy bad)
  for bad in ["(bits.contains word:0)", "(bits.intersects word:0 flag:1)",
              "(bits.contains word:256 const:0)"] do
    reject bad

/-- Stress compiler work independently of the size of the VM program.
Make sure rejection is due to the intended limit, not a syntax error. -/
private def checkExpansion : IO Unit := do
  -- Each helper doubles the number of comparisons. A conjunction of
  -- n comparisons emits 4n + (n - 1) instructions. With 128 + 64 + 8 + 4
  -- leaves that is 1,019. One more fits exactly, two must fail.
  let mut sums := "struct Q { a: u64, b: u64, c: u64 }
    predicate p0(x: Q) { require x.a + x.b <= x.c; }"
  for i in [:7] do
    let call := s!"require p{i}(x);"
    sums := sums ++ s!" predicate p{i+1}(x: Q)" ++ " { " ++ call ++ call ++ " }"
  let many := sums ++ " predicate all(x: Q) {
    require p7(x); require p6(x); require p3(x); require p2(x);"
  let finish := " } entry all { x.a = word:0; x.b = word:1; x.c = word:2; }"
  unless (← requireOk (many ++ finish)).length == 4 + 2 * 1019 do
    throw <| IO.userError "unexpected sum comparison cost"
  let full := many ++ " require p0(x);"
  unless (← requireOk (full ++ finish)).length == 4 + 2 * 1024 do
    throw <| IO.userError "failed to fill the instruction budget"
  let .error e := compileSource (full ++ " require p0(x);" ++ finish)
    | throw <| IO.userError "unbounded sum expansion"
  unless e.contains "expanded policy exceeds 1024 instructions" do throw <| IO.userError e

  -- Each projection doubles the number of copies of T in the next
  -- type. All those copies are phantom: only one flag reaches the VM.
  let mut records := "struct Pair<A,B> { ok: bool } struct R0<T> { ok: bool }"
  let mut path := "x"
  for i in [:16] do
    records := records ++ s!" struct R{i+1}<T>" ++ " { f: R" ++ toString i ++ "<Pair<T,T>> }"
    path := path ++ ".f"
    let source := records ++ s!" predicate p(x: R{i+1}<id>)" ++ " { require " ++
      path ++ ".ok; } entry p { " ++ path ++ ".ok = flag:0; }"
    if i == 11 then discard <| requireOk source
    if i == 15 then
      let .error e := compileSource source | throw <| IO.userError "unbounded type expansion"
      unless e.contains "type expansion budget" do throw <| IO.userError e

  -- 512 calls with 128 arguments cost 512 * 129 units, even though
  -- 512 loads and 511 ANDs still fit the instruction budget.
  let names := String.intercalate "," ((List.range 128).map fun i => s!"r{i}: F<T>")
  let args := String.intercalate "," (List.replicate 128 "x")
  let mut defs := "struct F<T> { ok: bool } predicate wide<T>(" ++ names ++
    ") { require r0.ok; } predicate p0(x: F<id>) { require wide(" ++ args ++ "); }"
  for i in [:9] do
    let call := s!"require p{i}(x);"
    defs := defs ++ s!" predicate p{i+1}(x: F<id>)" ++ " { " ++ call ++ call ++ " }"
    let source := defs ++ s!" entry p{i+1}" ++ " { x.ok = flag:0; }"
    if i == 7 then discard <| requireOk source
    if i == 8 then
      let .error e := compileSource source | throw <| IO.userError "unbounded call expansion"
      unless e.contains "call expansion budget" do throw <| IO.userError e

      -- The original first-order language already accepted this wide
      -- signature without type parameters. Only generic bindings are new.
      let plain := (source.replace "<T>" "").replace "<id>" ""
      unless (← requireOk plain).length == 4 + 2 * 1023 do
        throw <| IO.userError "ordinary call expansion changed"

/-- A change to the declaration or arm order cannot silently change
the host interface. Compare both independently against a fixed program. -/
private def checkCaveat : IO Unit := do
  let source ← IO.FS.readFile "../examples/caveat.shk"
  let read := "Caveat::ReadOnly => r.is_read,"
  let expires := "Caveat::ExpiresAt(deadline) => r.now < deadline,"
  let cases := "ReadOnly,\n    ExpiresAt(Timestamp),"
  let core := "(or (and flag:0 flag:1) (and (not flag:0) (lt word:0 word:1)))"
  for program in [source, core, source.replace cases "ExpiresAt(Timestamp), ReadOnly,",
      source.replace (read ++ "\n        " ++ expires) (expires ++ read)] do
    unless (← requireOk program) == CaveatExample.bytes do
      throw <| IO.userError "caveat layout differs from the proved program"

  -- Reversing the binding list, in contrast, changes the host contract.
  -- True must now select the deadline, even with the original arm order.
  let swapped := source.replace "[ReadOnly, ExpiresAt]" "[ExpiresAt, ReadOnly]"
  unless (← requireOk swapped) == (← requireOk
      "(or (and flag:0 (lt word:0 word:1)) (and (not flag:0) flag:1))") do
    throw <| IO.userError "selector followed declaration instead of entry"

  -- A declaration change needs a new layout AND a new arm. Once the
  -- host has assigned ForJob a position, point to the missing case.
  let more := (source.replace cases (cases ++ " ForJob(id),")).replace
    "flag:0 [ReadOnly, ExpiresAt];" "word:2 [ReadOnly, ExpiresAt, ForJob]; c.ForJob = id:0;"
  match compileSource more with
  | .ok _ => throw <| IO.userError "accepted a new variant with no arm"
  | .error err =>
    unless err.contains "missing variants: ForJob" do throw <| IO.userError err

  -- Mutate one part at a time. A payload is a local scalar, never a
  -- public field, a constructor, or an implicit conversion to its base.
  for (before, after) in [
      (cases, ""), (cases, "ReadOnly, ReadOnly"), (cases, cases ++ " More,"),
      ("ExpiresAt(Timestamp)", "ExpiresAt(u64)"), ("match c", "match r"),
      (read, ""), (read, read ++ read), (read, "_ => r.is_read,"),
      ("Caveat::ReadOnly", "Other::ReadOnly"), ("Caveat::ReadOnly", "Caveat::Other"),
      ("ReadOnly =>", "ReadOnly(x) =>"), ("ReadOnly =>", "ReadOnly if r.is_read =>"),
      ("(deadline)", ""), ("(deadline)", "(_)"), ("(deadline)", "(r)"),
      (read, "Caveat::ReadOnly => r.now < deadline,"),
      (read, "Caveat::ReadOnly => match c {},"),
      ("r.now < deadline", "r.now < c.ExpiresAt"), ("r.now < deadline", "!r.now < deadline"),
      ("require match", "require r.now < deadline; require match"),
      ("require match", "require Caveat::ReadOnly; require match"),
      ("::ReadOnly", ": :ReadOnly"), ("=>", "= >"),
      ("c = flag:0 [ReadOnly, ExpiresAt];", ""), ("c = flag:0", "c = flag:1"),
      ("flag:0 [", "id:0 ["), ("[ReadOnly, ExpiresAt]", "[ReadOnly, ReadOnly]"),
      ("[ReadOnly, ExpiresAt]", "[ReadOnly]"), ("[ReadOnly, ExpiresAt]", "[ReadOnly, Bad]"),
      ("c.ExpiresAt = word:1;", ""), ("word:1", "word:0"), ("word:1", "flag:2"),
      ("c.ExpiresAt =", "c.ReadOnly = word:2; c.ExpiresAt =")] do
    reject (source.replace before after)
  reject (source ++ "enum Unused { Bad(Request) }")
  reject (source ++ "enum Unused { Bad(Caveat) }")
  reject (source ++ "enum Unused { Bad(Missing) }")
  reject (source.replace expires "Caveat::ExpiresAt(r) => r.is_read,")
  reject (source.replace expires "Caveat::ExpiresAt(Request) => r.is_read,")
  reject (source.replace expires "Caveat::ExpiresAt(t) => r.now < deadline,")
  reject (source.replace "c = flag:0" "c = flag:2 [ReadOnly, ExpiresAt]; c = flag:0")

/-- Use a word for three alternatives. The helper renames the enum
and the caller negates the result, but not the selector's range test. -/
private def checkSelectors : IO Unit := do
  let source := "enum Kind { Ok(bool), For(id), Off }
    struct R { ok: bool, job: id }
    predicate choose(c: Kind, r: R) {
      require match c {
        Kind::Off => !r.ok,
        Kind::For(job) => job == r.job,
        Kind::Ok(value) => value,
      };
    }
    predicate policy(d: Kind, r: R) { require !choose(d, r); }
    entry policy {
      d = word:0 [Ok, For, Off];
      d.Ok = flag:1; d.For = id:1; r.ok = flag:0; r.job = id:0;
    }"
  let bytes ← requireOk source
  let core := "(and (le word:0 const:2)
    (not (or (or (and (eq.word word:0 const:0) flag:1)
                 (and (eq.word word:0 const:1) (eq.id id:1 id:0)))
             (and (eq.word word:0 const:2) (not flag:0)))))"
  unless bytes == (← requireOk core) do throw <| IO.userError "incorrect ordinal lowering"

  -- Both flags are true and the IDs differ. Negation admits the last
  -- two cases, but cannot admit an invalid selector, even one whose
  -- low byte looks valid. Inputs are complete, so denial is a result.
  for n in [0, 1, 2, 3, 255, 256, 257, 2^64 - 1] do
    let facts : Facts := ⟨fun _ => true, fun _ => n, fun i => ⟨List.replicate 16 i, by simp⟩⟩
    unless execute facts bytes 1024 == some (n == 1 || n == 2) do
      throw <| IO.userError s!"wrong answer for selector {n}"
  reject (source.replace "word:0" "flag:2")
  reject (source.replace "=> value," "=> choose(c, r),")
  reject (source.replace "=> value," "=> choose(value, r),")
  reject ((source.replace "c: Kind" "c: Other") ++ "enum Other { Ok(bool), For(id), Off }")

  -- A single case still requires position zero. A call in its arm
  -- passes a record; the contextual keywords remain legal names.
  let one := "enum E { A } struct enum { match: bool }
    predicate match(match: enum) { require match.match; }
    predicate p(e: E, x: enum) { require !match e { E::A => match(x) }; }
    entry p { e = word:0 [A]; x.match = flag:0; }"
  unless (← requireOk one) == (← requireOk
      "(and (le word:0 const:0) (not (and (eq.word word:0 const:0) flag:0)))") do
    throw <| IO.userError "incorrect singleton lowering"
  reject (one.replace "word:0" "flag:1")

  -- Even an unused word selector must be recognized. The inclusive
  -- upper bound of 255 keeps the guard compact even with 256 cases.
  let names := fun n => (List.range n).map (fun i => s!"V{i}")
  let wide := fun n test =>
    let order := String.intercalate "," (names n)
    "enum E {" ++ order ++ "} struct R { ok: bool }
     predicate p(e: E, r: R) { require " ++ test ++ "; }
     entry p { e = word:0 [" ++ order ++ "]; r.ok = flag:0; }"
  unless (← requireOk (wide 256 "r.ok")) == (← requireOk "(and (le word:0 const:255) flag:0)") do
    throw <| IO.userError "incorrect full-width selector bound"
  reject (wide 257 "r.ok")

  -- A word arm takes three instructions for equality, one load, and
  -- one AND. Add n - 1 ORs and four instructions for the entry guard:
  -- 6*n + 3. Folding OR left lets 170 arms fit in 1,023 instructions
  -- without keeping 170 values on the stack. One more arm cannot fit.
  let dispatch := fun n =>
    let arms := (names n).map fun key => "E::" ++ key ++ " => r.ok,"
    wide n ("match e {" ++ String.join arms ++ "}")
  unless (← requireOk (dispatch 170)).length == 4 + 2 * 1023 do
    throw <| IO.userError "incorrect wide match size"
  reject (dispatch 171)

/-- Keep two hex digits per byte, including leading zeros. Division by
16 selects the high digit and the remainder gives the low one. -/
private def hex (bytes : List UInt8) : String :=
  String.ofList <| bytes.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]

/-- Project the same grant, query, and clock sample in two ways. `facts`
supplies the Rust table columns in slot order. `decide` computes the
expected Boolean directly from the proposition on the original records.
An incorrect slot assignment can therefore disagree with the answer. -/
private def row (name : String) (g : Grant) (q : Query) (t : Sample) : String :=
  let f := Status.facts g q t
  let permitted := decide (allowed g q t)
  String.intercalate " " <|
    [name, toString permitted] ++
    (List.range 2).map (fun i => toString (f.flags i.toUInt8)) ++
    (List.range 9).map (fun i => toString (f.words i.toUInt8)) ++
    (List.range 4).map (fun i => hex (f.ids i.toUInt8).val)

/-- Write the program once, then vary the inputs. The ordinary grant
covers ticks 10 through 39, while the certificate covers Unix seconds
100 through 499. Vary each clock independently to test both boundaries. -/
private def vectors : String :=
  -- For `m = u64::MAX`, the age at tick m is one tick if the grant
  -- began at m - 1. A lifetime of three puts the endpoint at m + 2
  -- and admits that tick. A lifetime of one ends exactly at m and denies it.
  let m := 2^64 - 1
  let t := sample 10
  let edge := { grant with claimed := m - 1, lifetime := 3 }

  -- `·` marks the missing argument. `caseAt` keeps the grant and query
  -- fixed so each call supplies just the case name and sample.
  let caseAt := (row · grant query)
  String.intercalate "\n" [
    hex Status.program,
    "case allowed bound revoked reader owner subject from unix until claimed lifetime elapsed job grantJob window grantWindow",
    caseAt "admit" t,
    caseAt "unbound" { t with bound := false },
    caseAt "revoked" { t with revoked := true },
    row "owner" { grant with owner := grant.reader } query t,
    row "subject" grant { query with subject := 3 } t,
    row "job" grant { query with job := ident 0xab } t,
    caseAt "window" { t with window := ident 0xab },
    caseAt "before-cert" { t with unix := 99 },
    caseAt "cert-start" { t with unix := 100 },
    caseAt "cert-last" { t with unix := 499 },
    caseAt "cert-end" { t with unix := 500 },
    caseAt "before-grant" (sample 9),
    caseAt "grant-last" (sample 39),
    caseAt "grant-end" (sample 40),
    row "empty" { grant with lifetime := 0 } query t,
    row "past-max" edge query (sample m),
    row "exact-max" { edge with lifetime := 1 } query (sample m), ""
  ]

/-- The default mode checks the committed fixture. Only an explicit
`--write-fixtures` replaces it. Review any change to bytes or decisions. -/
def main (args : List String) : IO Unit := do
  -- Check the policies against their pinned bytes before comparing
  -- anything produced by the driver or updating the Rust test data.
  checkFrontend
  checkQuota
  checkWords
  checkGenerics
  checkExpansion
  checkCaveat
  checkSelectors
  let code ← checkSurface
  let grantCode ← requireOk (← IO.FS.readFile "../examples/grant.shk")
  unless grantCode == Shikaku.Grant.program do
    throw <| IO.userError "compiled grant bytes differ from the proved program"

  let path := "../rust/tests/fixtures/status.txt"
  match args with
  | ["--write-fixtures"] => IO.FS.writeFile path vectors
  | [] | ["--binaries", _, _] =>
    -- In-memory equality alone would miss a stale or truncated .shkc
    -- file. Compare both files when their paths are available.
    if let ["--binaries", grantFile, statusFile] := args then
      for (file, expected) in [(grantFile, grantCode), (statusFile, code)] do
        unless (← IO.FS.readBinFile file).toList == expected do
          throw <| IO.userError s!"{file}: driver output differs from proved bytes"

    unless (← IO.FS.readFile path) == vectors do
      throw <| IO.userError "fixture mismatch: review policy, bindings, and bytecode"
    IO.println "Core and named policies, compiler output, and ShellGuard vectors agree."
  | _ => throw <| IO.userError "usage: lake env lean --run Check.lean [--binaries GRANT STATUS | --write-fixtures]"
