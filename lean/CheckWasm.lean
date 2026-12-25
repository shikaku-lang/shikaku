import Shikaku

/-!
# Generate boundary cases for the [Wasm comparison](../tests/wasm/src/main.rs)

The CLI produces the grant, status, and quota modules. Add quota
variants and boundary cases here. Each pair contains the
bytes the Rust VM reads and the Wasm module specialized from them.
Run from `lean/` as described in [the guide](../docs/WASM.md).
-/

open Shikaku

/-- Put the tests through the same bytecode boundary as a caller that
received a compiled policy. Fail the suite on either compilation error. -/
private def examplePair (name source : String) : IO Unit := do
  let .ok bytes := compileSource source
    | throw <| IO.userError s!"{name}: invalid source"
  let some p := specialize bytes 1024
    | throw <| IO.userError s!"{name}: specialization failed"
  IO.FS.writeBinFile s!".lake/wasm/{name}.shkc" ⟨bytes.toArray⟩
  IO.FS.writeBinFile s!".lake/wasm/{name}.wasm" (Wasm.render p)

def main : IO Unit := do
  -- Keep the quota's three slots fixed while changing the comparison.
  -- The Rust driver checks each v0.2 sum relation and the opposite
  -- of the original policy against a sum wide enough for two full words.
  let quota ← IO.FS.readFile "../examples/quota.shk"
  let variant := quota.replace "q.used + q.request <= q.limit"
  examplePair "below" (variant "q.used + q.request < q.limit")
  examplePair "exact" (variant "q.used + q.request == q.limit")
  examplePair "over" (variant "q.limit < q.used + q.request")

  -- The largest compact literal is a constant, not an input slot. Only
  -- the used count and the limit should appear in the Wasm signature.
  examplePair "over255" "struct Quota { used: u64, limit: u64 }
    predicate over(q: Quota) { require q.limit < q.used + 255; }
    entry over { q.used = word:0; q.limit = word:1; }"

  -- Signed LEB changes length at 64, unsigned at 128. Mixing them up
  -- would make 127 negative (a large unsigned word), breaking the
  -- comparison with 128. This function requires no arguments.
  examplePair "literals" <|
    "(and (or false true) (and (lt const:63 const:64) " ++
    "(and (lt const:64 const:127) (and (lt const:127 const:128) (lt const:128 const:255)))))"

  -- Compare each constant against an independent argument so that a
  -- bad encoding cannot hide behind two identically wrong constants.
  -- Cover the first wide value, both sides of the i64 sign boundary,
  -- the signed LEB transition from -65 to -64, and all bits set.
  examplePair "wide" "struct Values { a: u64, b: u64, c: u64, d: u64, e: u64, f: u64 }
    predicate check(v: Values) {
      require v.a == 256;
      require v.b == 9223372036854775807;
      require v.c == 9223372036854775808;
      require v.d == 18446744073709551551;
      require v.e == 18446744073709551552;
      require v.f == 18446744073709551615;
    }
    entry check {
      v.a = word:0; v.b = word:1; v.c = word:2;
      v.d = word:3; v.e = word:4; v.f = word:5;
    }"

  -- Keep the same two arguments while varying the bit predicate.
  let bits := "struct Rights { held: u64, requested: u64 }
    predicate check(r: Rights) { require contains_bits(r.held, r.requested); }
    entry check { r.held = word:0; r.requested = word:1; }"
  examplePair "contains" bits
  examplePair "intersects" (bits.replace "contains_bits" "intersects_bits")

  -- Reach both sides of a packed flag boundary and the last slot of
  -- every table. Parameter indices and section lengths exceed 127.
  examplePair "high" <|
    "(and (and flag:0 (and flag:31 (and flag:32 flag:255))) " ++
    "(and (lt word:0 word:255) (eq.id id:0 id:255)))"

  -- A unary chain keeps the VM stack at depth one while taking the
  -- recursion depth of the backend to its maximum for valid bytecode.
  examplePair "deep" (String.join (List.replicate 1023 "(not ") ++
    "flag:0" ++ String.ofList (List.replicate 1023 ')'))
