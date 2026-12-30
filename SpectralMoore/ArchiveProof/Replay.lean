import Lean

/- Import only the already rechecked core and the Mathlib modules needed by the new checker. -/
open Lean

def main (args : List String) : IO Unit := do
  let libs := ["Maxima","UnitTests","Mathlib.Data.Nat.Prime.Basic",
    "Mathlib.Data.Nat.Factorial.Basic","Mathlib.Algebra.IsPrimePow","Mathlib.Data.List.Basic"]
  let panels := (List.range 74).map fun n =>
    if n < 10 then "Panel0" ++ toString n else "Panel" ++ toString n
  let ids := ["FastCoverage","FastRows","Compact"] ++ panels ++ ["SurveyList","AllSurvey"]
  let _ := args
  initSearchPath (← findSysroot)
  let mods : Array Import := libs.toArray.map fun x => {module := x.toName}
  let mut kernel := (← importModules mods {} 0).toKernelEnv
  let mut count := 0
  let mut skipped := 0
  for id in ids do
    let obj := System.FilePath.mk ("build/" ++ id ++ ".olean")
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
  for goal in [`MooreArithmetic.Archive.okSurvey,`MooreArithmetic.Archive.survey_maxima,
      `MooreArithmetic.Archive.survey_count,`MooreArithmetic.Archive.survey_maximizers] do
    unless (kernel.find? goal).any (fun ci => ci matches .thmInfo _) do
      throw (IO.userError s!"Missing theorem {goal}")
  IO.println s!"Verified {ids.length} modules and {count} logical declarations. Skipped {skipped} compiler entries."


