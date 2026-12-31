import Shikaku.Agreement

/-!
# Can a borrowed byte range stand in for a helper parameter?

After `let [_, body @ ..] = x.data;` on four bytes, the helper must
see exactly the last three. Read small [named policies](Shikaku/Surface.lean)
and check their inferred types, name resolution, and evaluation on
concrete inputs before any bytecode is emitted.
-/

set_option autoImplicit false

open Shikaku Surface

private def check (source : String) : IO Checked := do
  match checkNamed source with
  | .ok entry => return entry
  | .error msg => throw <| IO.userError s!"{msg}\n{source}"

private def reject (source : String) : IO Unit := do
  if let .ok _ := checkNamed source then throw <| IO.userError s!"unexpectedly accepted {source}"

private def expect (source : String) (bytes : List UInt8)
    (answer : Except Bytes.Error Bool := .ok true) (facts : Facts := representatives) :
    IO Unit := do
  let entry ← check source
  let got := entry.eval facts [bytes]
  -- Reconstruct just the tables the file asks for. Use the checked
  -- source facts for the selector and the one possible payload.
  let .ok code := compileProgram source | throw <| IO.userError s!"assembly failed: {source}"
  let some p := Pattern.validate code | throw <| IO.userError "invalid pattern program"
  let inputs : FiniteFacts := {
    flags := (List.range p.inputs.flags).map fun i => facts.flags i.toUInt8
    words := (List.range p.inputs.words).map fun i => (facts.words i.toUInt8).toUInt64 }
  let result := p.evaluate inputs [bytes] p.steps p.pairs p.reads
  match result, got with
  | .ok a, .ok b => unless a == b do throw <| IO.userError s!"decision changed: {source}"
  | .error a, .error b => unless a == b do throw <| IO.userError s!"error changed: {source}"
  | _, _ => throw <| IO.userError s!"admission changed: {source}"
  match got, answer with
  | .ok a, .ok b => if a == b then return
  | .error a, .error b => if a == b then return
  | _, _ => pure ()
  throw <| IO.userError s!"expected {repr answer}, got {repr got} on {bytes}\n{source}"

private def policy (body : String) (ty : String := "[u8; 0..=8]") : String :=
  "struct R { data: " ++ ty ++ " } predicate p(x: R) { " ++ body ++
    " } entry p { x.data = bytes:0; }"

/-- Only a capture named `_` discards a field. Even `let` and `bits`
can name locals. Each call of `bits` must have its own two nibbles. -/
private def names : IO Unit := do
  expect (policy "let [bits, let, .., tail] = x.data; require bits + let == tail;") [1, 2, 4, 3]
  let twice := policy "
    let [left: [u8; 1], .., right: [u8; 1]] = x.data;
    require bits(left);
    require !bits(right);" ++ "
    predicate bits(bits: [u8; 1]) {
        let bits [hi: uint<4>, lo: uint<4>] = bits;
        require hi == lo;
    }"
  expect twice [0x44, 0x45]
  expect twice [0x44, 0x44] (.ok false)
  expect twice [0x44] (.error .recognition)
  reject (twice.replace "hi: uint<4>" "bits: uint<4>" |>.replace "hi ==" "bits ==")

  -- Preserve calls on records even when the name denotes a built-in
  -- on views. A bit test takes words, so two views can call a helper.
  let mixed := "
    struct A { ok: bool, b: [u8; 1], unused: u64 }
    predicate p(x: A) {
        let [v] = x.b;
        require contains_bits(v, v);
        require intersects_bits(v, 1);
        require contains_bits(x.b, x.b);
        require len(x);
        require len(x.b,) == 1;
        require bytes_equal(x, x);
        require bytes_equal(x.b, x.b);
    }
    predicate len(z: A) { require z.ok; }
    predicate bytes_equal(a: A, b: A) { require a.ok; require b.ok; }
    predicate contains_bits(a: [u8; 1], b: [u8; 1]) { require bytes_equal(a, b); }
    entry p { x.ok = flag:0; x.b = bytes:255; x.unused = word:255; }"
  let p ← check mixed

  -- The unused host word still occupies 255. The captured integer
  -- receives the next slot, leaving the host's byte contract unchanged.
  unless p.patterns == [⟨255, [.bind 8 254], .exact, []⟩] && p.contracts == [(255, .exact 1)] do
    throw <| IO.userError "pattern local collided with the host layout"

  -- A declaration with the same byte signature as a built-in would
  -- make a call on a borrowed view ambiguous.
  reject ("predicate len(a: [u8; 0..=8]) { require len(a) == 0; } " ++
    policy "require len(x.data);")
  reject ("predicate bytes_equal(a: [u8; 0..=8], b: [u8; 0..=8]) { require len(a) == len(b); } " ++
    policy "require bytes_equal(x.data, x.data);")

/-- Length and literal tests in a helper survive negation, an already
true alternative, and a call in the other arm of a match. -/
private def recognition : IO Unit := do
  let tag := "predicate tag(v: [u8; 0..=8]) { let [127, ..] = v; require len(v) == 1; } "
  let negated := tag ++ policy "require !tag(x.data);"
  expect negated [127] (.ok false)
  expect negated [127, 0]
  expect negated [] (.error .recognition)
  expect negated [126] (.error .recognition)
  expect (tag ++ policy "require len(x.data) == 1 || tag(x.data);") [126] (.error .recognition)
  expect (policy "let [unused] = x.data; require len(x.data) == 0;") [] (.error .recognition)

  -- A false selector chooses Mask. On [126], the active arm accepts
  -- every bit in mask, but the inactive Tag arm still needs 127.
  let arms := tag ++ "
    enum Mode { Tag, Mask(u8) }
    struct R { data: [u8; 0..=8] }
    predicate p(x: R, mode: Mode) {
        let [mask] = x.data;
        require match mode {
            Mode::Tag => tag(x.data),
            Mode::Mask(n) => contains_bits(n, mask),
        };
    }
    entry p { mode = flag:0 [Tag, Mask]; mode.Mask = word:0; x.data = bytes:0; }"
  let allBits := { representatives with words := fun _ => 255 }
  expect arms [127] (.ok true) allBits
  expect arms [127] (.ok false)
  expect arms [126] (.error .recognition) allBits
  reject (arms.replace "Mask(n) => contains_bits(n," "Mask(mask) => contains_bits(mask,")

/-- Generic declarations are checked once for every legal substitution.
In particular a byte length can be zero unless it also supplies a width. -/
private def generics : IO Unit := do
  let forward := "
    predicate borrow<const M: nat>(bytes: [u8; M]) {
        let [same: [u8; M], empty @ ..] = bytes;
        require bytes_equal(same, bytes);
        require len(empty) == 0;
    }
    predicate relay<const N: nat>(data: [u8; N]) {
        let [body @ ..] = data;
        require borrow(body);
    }"
  expect (forward ++ policy "require relay(x.data);" "[u8; 0]") []
  expect (forward ++ policy "
    let [_, body @ ..] = x.data;
    require relay(body);
    require borrow(x.data);" "[u8; 4]") [1, 2, 3, 4]

  -- Eight fields of N bits take N whole bytes. Widths 1 and 64
  -- both work. A literal of 2 would fail at the smaller endpoint.
  let widths := "
    predicate fields<const N: nat>(v: [u8; N]) {
        let bits [a: uint<N>, b: uint<N>, _: uint<N>, _: uint<N>,
                  _: uint<N>, _: uint<N>, _: uint<N>, _: uint<N>] = v;
        require a == b;
    }"
  let call := fun ty => policy "require fields(x.data);" ty
  expect (widths ++ call "[u8; 1]") [0]
  expect (widths ++ call "[u8; 64]") (List.replicate 64 0)
  reject (widths ++ call "[u8; 0]")
  reject (widths ++ call "[u8; 65]")
  reject (widths.replace "_: uint<N>" "2: uint<N>" ++ call "[u8; 8]")

  -- Each layout works at this particular N = 8. The first can
  -- overrun an empty input, and the second can end inside a byte.
  for pattern in ["[_, ..]", "bits [a: uint<N>, ..]"] do
    reject ("predicate g<const N: nat>(v: [u8; N]) { let " ++ pattern ++
      " = v; require len(v) == 8; } " ++ policy "require g(x.data);" "[u8; 8]")

  -- The two remainders both have length 65 - M. Since M supplies
  -- a width, M <= 64, leaving room for one more byte, possibly only one.
  let nested := "
    struct T<const N: nat> { n: uint<N>, data: [u8; 65] }
    predicate same<const N: nat>(a: [u8; N], b: [u8; N]) { require bytes_equal(a, b); }
    predicate g<const M: nat>(r: T<M>) {
        let [_: [u8; M], left @ ..] = r.data;
        let [right @ .., _: [u8; M]] = r.data;
        let [_, tail @ ..] = right;
        require same(left, right);
    }
    predicate p(t: T<2>) { require g(t); }
    entry p { t.n = word:0; t.data = bytes:0; }"
  expect nested (List.replicate 65 0)
  reject (nested.replace "[_, tail" "[_, _, tail")
  reject (nested.replace "same(left, right)" "same(left, tail)")

private def boundaries : IO Unit := do
  -- A bounded source keeps a bounded middle, including when its
  -- actual length reaches the maximum. An exact middle has another type.
  let tail := "predicate fits(v: [u8; 0..=7]) { require len(v) == 3; } "
  let body := "let [_, tail @ ..] = x.data; require fits(tail);"
  expect (tail ++ policy body) [0, 1, 2, 3]
  expect (tail ++ policy body) (List.replicate 8 0) (.ok false)
  reject (tail ++ policy body "[u8; 8]")
  reject (tail ++ policy body "[u8; 0..=7]")
  expect (policy "let [] = x.data; require len(x.data) == 0;") []
  expect (policy "let bits [] = x.data; require len(x.data) == 1;") [3] (.error .recognition)
  expect (policy "let [_ @ .., _, _] = x.data; require len(x.data) == 2;") [1, 2]

  -- Fill the two banks independently. Zero-length views need a
  -- position even though they consume no input bytes.
  let words := (List.range 32).map fun i => s!"a{i}"
  let views := (List.range 32).map fun i => s!"b{i}: [u8; 0]"
  let many := fun xs => policy
    ("let [" ++ String.intercalate ", " xs ++ "] = x.data; require len(x.data) == 32;")
    "[u8; 0..=33]"
  expect (many (words ++ views)) (List.replicate 32 0)
  reject (many ("extra" :: words))
  reject (many ("extra: [u8; 0]" :: views))

  -- These examples each violate a binding, type, or layout rule.
  -- Keep the decision independent of the names the pattern introduces.
  for pattern in ["[x]", "[a, a]", "[a @ .., ..]", "[a @ .., b @ ..]", "[256]", "[256: u8]",
      "[3: u16]", "[1@ :u8]", "[_: [u8; 0..=1]]", "[1: [u8; 1]]", "[a @ . .]", "[a @ ..=]",
      "[_: [u8; 9]]", "[a: [u8; 18446744073709551615], _: [u8; 1]]", "bits [a]", "bits [0]",
      "bits [1: uint<0>]", "bits [_: uint<65>]", "bits [a: uint<4>, .., b: uint<4>]",
      "bits [a: uint<7>, s: [u8; 2], b: uint<1>]", "bits [8: uint<3>, _: uint<5>]"] do
    reject (policy ("let " ++ pattern ++ " = x.data; require len(x.data) == 0;"))
  reject (policy "let [v @ ..] = x.data; let [v] = v; require len(x.data) == 0;")
  reject (policy "let [n, body: [u8; n]] = x.data; require n == len(body);")
  reject (policy "let [n] = tail; let [tail @ ..] = x.data; require n == 0;")
  reject (policy "let [v] = x.data; require len(v) == 0;")
  reject (policy "let [v] = x.data; require v == 256;")
  reject (policy "let [v] = x.data; require v;")
  reject (policy "let [v] = x.data; require v == 0;" "[u8; 2]")

/-- Compare the whole fixture with the expected names, ordinary compiler
output, and original source. Return the bytes to compare two policies. -/
private def expectFixture (source input labels : String) : IO (List UInt8) := do
  let .ok bytes := compileProgram source | throw <| IO.userError s!"failed to compile {source}"
  let .ok text := agreement source | throw <| IO.userError s!"missing fixture for {source}"
  let wire := String.intercalate " " (bytes.map toString)
  unless text == s!"SHK-AGREEMENT-1\n{input}\n{labels}\n{wire}\n{source}" do
    throw <| IO.userError s!"unexpected fixture for {source}"
  return bytes

/-- A consistent rename changes the labels without changing the bytes.
Redirecting one use to a same-width neighbour must have the opposite
effect. -/
private def fixtures : IO Unit := do
  -- The entry supplies p.message. Its helper captures three integers,
  -- two of them unused. All three names must survive in source order.
  let midi ← IO.FS.readFile "../examples/midi.shk"
  let labels := "255:channel 254:note 253:velocity"
  let bytes ← expectFixture midi "message 3" labels
  let renamed ← expectFixture (midi.replace "velocity" "strike") "message 3"
    "255:channel 254:note 253:strike"
  let redirected ← expectFixture (midi.replace "require velocity" "require note") "message 3" labels
  unless renamed == bytes && redirected != bytes do
    throw <| IO.userError "changed the wrong MIDI binding"

  -- A skipped integer consumes bits, but has no name or local slot.
  -- Keep the final projection as the input label. Preserve the UTF-8
  -- comment and CRLF without adding a newline at the end of the file.
  let nested := "// ½ byte\r\nstruct Inner { packet: [u8; 1] } struct R { raw: Inner }
    predicate p(x: R) { let bits [_: uint<4>, key: uint<4>] = x.raw.packet; require key == 0; }
    entry p { x.raw.packet = bytes:0; }"
  discard <| expectFixture nested "packet 1" "255:key"
  discard <| expectFixture (policy "let [_] = x.data; require len(x.data) == 1;" "[u8; 1]")
    "data 1" ""
  discard <| expectFixture (policy "let [] = x.data; require len(x.data) == 0;" "[u8; 0]")
    "data 0" ""

  -- Every case below is legal Shikaku. The exhaustive checker cannot
  -- promise complete coverage for these shapes, so reject them early.
  let exact := policy "let [v] = x.data; require v == 0;" "[u8; 1]"
  for source in [
      exact.replace "bytes:0" "bytes:1",
      exact.replace "[u8; 1]" "[u8; 0..=1]",
      exact.replace "[v]" "[v, ..]",
      exact.replace "let [v]" "let [_] = x.data; let [v]",
      policy "require len(x.data) == 1;" "[u8; 1]",
      policy "let [v: [u8; 1]] = x.data; require len(v) == 1;" "[u8; 1]",
      policy "let [_: [u8; 1]] = x.data; require len(x.data) == 1;" "[u8; 1]",
      (exact.replace "data:" "extra: bool, data:").replace "x.data =" "x.extra = flag:0; x.data ="
    ] do
    discard <| check source
    if let .ok _ := agreement source then throw <| IO.userError s!"unexpected fixture for {source}"

def main : IO Unit := do
  fixtures
  names
  recognition
  generics
  boundaries
