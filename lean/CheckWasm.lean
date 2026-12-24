import Shikaku

/-!
# Generate boundary cases for the [Wasm comparison](../tests/wasm/src/main.rs)

The CLI produces the grant, status, and quota modules. Add three boundary
scenarios here. Each pair contains exactly the bytes the Rust VM will
read and the standalone Wasm module specialized from those same bytes.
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
  -- Signed LEB changes length at 64, unsigned at 128. Mixing them up
  -- would make 127 negative (a large unsigned word), breaking the
  -- comparison with 128. This function requires no arguments.
  examplePair "literals" <|
    "(and (or false true) (and (lt const:63 const:64) " ++
    "(and (lt const:64 const:127) (and (lt const:127 const:128) (lt const:128 const:255)))))"

  -- Reach both sides of a packed flag boundary and the last slot of
  -- every table. Parameter indices and section lengths exceed 127.
  examplePair "high" <|
    "(and (and flag:0 (and flag:31 (and flag:32 flag:255))) " ++
    "(and (lt word:0 word:255) (eq.id id:0 id:255)))"

  -- A unary chain keeps the VM stack at depth one while taking the
  -- recursion depth of the backend to its maximum for valid bytecode.
  examplePair "deep" (String.join (List.replicate 1023 "(not ") ++
    "flag:0" ++ String.ofList (List.replicate 1023 ')'))
