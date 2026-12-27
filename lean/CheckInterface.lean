import Shikaku.Interface

/-!
# Does the descriptor track the checked entry?

Pin the [fingerprint](../examples/fingerprint.shk) to the 95 bytes in
[the format proposal](../docs/INTERFACE.md#a-test-vector). Then change
one part of a binding at a time. A test that expects a new descriptor
requires both versions to pass the full frontend.
-/

set_option autoImplicit false

open Shikaku.Surface

private def descriptor (source : String) : IO (List UInt8) := do
  match interfaceBytes source with
  | .ok bytes => return bytes
  | .error msg => throw <| IO.userError msg

/-- In the example, the record application supplies one constant, 64.
The two slots give an exact length of 32 and an upper bound of 64. -/
private def fingerprint : List UInt8 := [
  0x53, 0x48, 0x4b, 0x49, 0x01, 0x07, 0x6d, 0x61, 0x74, 0x63, 0x68, 0x65, 0x73, 0x01, 0x00, 0x01,
  0x66, 0x06, 0x10, 0x46, 0x69, 0x6e, 0x67, 0x65, 0x72, 0x70, 0x72, 0x69, 0x6e, 0x74, 0x43, 0x68,
  0x65, 0x63, 0x6b, 0x01, 0x00, 0x08, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00,
  0x03, 0x00, 0x00, 0x00, 0x01, 0x08, 0x65, 0x78, 0x70, 0x65, 0x63, 0x74, 0x65, 0x64, 0x03, 0x20,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x01, 0x00, 0x00, 0x01, 0x09, 0x63, 0x61, 0x6e,
  0x64, 0x69, 0x64, 0x61, 0x74, 0x65, 0x04, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Rejection would pass an inequality check over two Except results.
Compare successful outputs only, including for unused inputs. -/
private def changed (label a b : String) : IO Unit := do
  if (← descriptor a) == (← descriptor b) then
    throw <| IO.userError s!"unchanged interface after changing {label}"

def main : IO Unit := do
  let source ← IO.FS.readFile "../examples/fingerprint.shk"
  -- The explicit octet width and its alias must give the same exact
  -- and bounded contracts, including the tags in the pinned vector.
  for spelling in [source, source.replace "[u8;" "[uint<8>;"] do
    unless (← descriptor spelling) == fingerprint do
      throw <| IO.userError "fingerprint interface vector differs"
  let empty := source.replace "[u8; 32]" "[u8; 0]"
  changed "zero-length contract" empty (empty.replace "[u8; 0]" "[u8; 0..=0]")
  if let .ok _ := interfaceBytes (source.replace "bytes:1" "bytes:0") then
    throw <| IO.userError "duplicate slot received an interface"

  -- The final slot takes 5 header bytes, 10 for the length and
  -- "candidate", and 9 for its bounded type. Its table and index
  -- start at 95 - 24 = 71. Its maximum length fills bytes 87 to 94.
  let largest := (source.replace "<64>" "<18446744073709551615>").replace "bytes:1" "bytes:255"
  let full ← descriptor largest
  unless full[71]? == some 3 && full[72]? == some 255 &&
      full.drop 87 == List.replicate 8 255 do
    throw <| IO.userError "last byte slot or maximum extent was truncated"

  -- Binding order, parameter order, type aliases, and the decision
  -- can all vary while the host supplies the same named values.
  let lease ← IO.FS.readFile "../examples/lease.shk"
  let reordered := (lease.replace "x: Lease<JobId>, y: Lease<JobId>"
    "y: Lease<JobId>, x: Lease<JobId>").replace "x.resource = id:3;\n    x.until = word:0;"
    "x.until = word:0; x.resource = id:3;"
  let revised := (reordered.replace "u64" "uint<64>").replace "<=" "<"
  unless (← descriptor lease) == (← descriptor revised) do
    throw <| IO.userError "source spelling or predicate affected the interface"
  changed "unread resource" lease (lease.replace "Lease<JobId>" "Lease<WindowId>")
  changed "nominal width" lease (lease.replace "u64" "u32")

  -- A user-defined u takes an ordinary constant, so 65 is legal here.
  -- The record name is part of the interface. The field named uint
  -- can still use the built-in type of the same name.
  let record := "struct u<const N: nat> { uint: uint<4> }
    predicate p(x: u<65>) { require x.uint == 1; }
    entry p { x.uint = word:0; }"
  changed "record named u" record (record.replace "u<" "Other<")

  -- The same leaf path and storage remain after the nested type
  -- changes. A list of only the final projected types would miss it.
  let nested := "struct Inner<T> { ok: T } struct Outer { inner: Inner<bool> }
    predicate check(x: Outer) { require x.inner.ok; }
    entry check { x.inner.ok = flag:0; }"
  changed "intermediate record" nested (nested.replace "Inner" "Other")

  let caveat ← IO.FS.readFile "../examples/caveat.shk"
  changed "selector order" caveat (caveat.replace "[ReadOnly, ExpiresAt]" "[ExpiresAt, ReadOnly]")
  let status ← IO.FS.readFile "../examples/status.shk"
  let swap := ((status.replace "word:4" "word:9").replace "word:8" "word:4").replace "word:9" "word:8"
  changed "clock slots" status swap

  -- Each of 256 leaves repeats the concrete type of its parent.
  -- Its 32 phantom pairs each encode two IDs with a tag, a 64-byte
  -- name, its length, and the ID base tag. Those 256 * 64 * 67 bytes
  -- alone exceed 1 MiB. Check for failure after source checking.
  let id := String.ofList (List.replicate 64 'A')
  let keys := String.intercalate "," ((List.range 32).map fun i => s!"T{i}")
  let args := String.intercalate "," (List.replicate 32 s!"Pair<{id},{id}>")
  let fields := String.intercalate "," ((List.range 256).map fun i => s!"f{i}: bool")
  let bindings := String.join ((List.range 256).map fun i => s!"x.row.f{i} = flag:{i};")
  let large := "struct " ++ id ++ "(id); struct Pair<U,V> { first: U, second: V }
    struct Row<" ++ keys ++ "> {" ++ fields ++ "}
    struct Outer { row: Row<" ++ args ++ "> }
    predicate active(x: Outer) { require x.row.f0; }
    entry active {" ++ bindings ++ "}"
  match interfaceBytes large with
  | .error "interface exceeds 1 MiB" => pure ()
  | .error msg => throw <| IO.userError msg
  | .ok _ => throw <| IO.userError "oversized interface accepted"
