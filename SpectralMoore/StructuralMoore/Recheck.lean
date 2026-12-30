import Lean

/- A standalone verifier for the modular Lean 4.36 build. Only external
Mathlib modules are imported. Each project's full private payload is checked
in dependency order. Audit.lean separately checks target dependencies. -/
open Lean

def main (args : List String) : IO Unit := do
  let libs := args.takeWhile (· != "--local")
  let ids := args.drop (libs.length+1)
  if ids.isEmpty || libs.isEmpty || !libs.all (·.startsWith "Mathlib.") then
    throw (IO.userError "Expected Mathlib imports and local modules")
  initSearchPath (← findSysroot)
  let mods : Array Import := libs.toArray.map fun x => {module := x.toName}
  let mut kernel := (← importModules mods {} 0).toKernelEnv
  let mut count := 0
  let mut skipped := 0
  for id in ids do
    let obj := System.FilePath.mk (".lake/build/lib/lean/" ++ id ++ ".olean")
    let parts ← readModuleDataParts #[obj, OLeanLevel.server.adjustFileName obj,
      OLeanLevel.private.adjustFileName obj]
    let some (data,_) := parts.back? | throw (IO.userError s!"Empty file {id}")
    let mut ds : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c matches .axiomInfo _ then throw (IO.userError s!"Project axiom {c.name}")
      if c.isUnsafe || c.isPartial then
        IO.println s!"Compiler-only entry {c.name}"
        skipped := skipped+1
      else
        count := count+1
      ds := ds.insert c.name c
    if ds.size != data.constants.size || ds.isEmpty then
      throw (IO.userError s!"Bad payload {id}")
    kernel ← kernel.replay ds
    for c in data.constants do
      if c.isUnsafe || c.isPartial then continue
      unless (kernel.find? c.name).any (fun ci => ci.type == c.type) do
        throw (IO.userError s!"Missing or changed declaration {c.name}")
    IO.println s!"Rechecked {id} ({ds.size} entries)"
    (← IO.getStdout).flush
  for goal in [`SharpMoore.General.verified_endpoints,`SharpMoore.General.verified_maxima,
      `SharpMoore.General.equality_iff,`SharpMoore.thirty_ordered,
      `MooreArithmetic.all_maximizers,`MooreArithmetic.endpoints,`MooreArithmetic.count_degrees,
      `MooreArithmetic.maxima,`MooreArithmetic.thin_sequence,`MooreArithmetic.uniform_excess,
      `MooreArithmetic.odd_multiplier,
      `MooreArithmetic.exceptional_orders,`MooreArithmetic.valid_additional,
      `MooreArithmetic.even_certificate_plateau,`MooreArithmetic.cut_plateau,
      `MooreArithmetic.ThirtyTimes.plateau,`MooreArithmetic.CubeFamily.plateau] do
    unless (kernel.find? goal).any (fun ci => ci matches .thmInfo _) do
      throw (IO.userError s!"Missing theorem {goal}")
  IO.println s!"Verified {ids.length} modules and {count} logical declarations. Skipped {skipped} compiler entries."
