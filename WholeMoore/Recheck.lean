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
        skipped := skipped+1
        IO.println s!"Compiler entry excluded from logical count: {c.name}"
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
  for goal in [`MooreDensity.infinite_exact,
      `MooreDensity.exceptional_count,
      `MooreDensity.lower_density,
      `MooreDensity.contribution,
      `MooreDensity.progression_density,
      `MooreDensity.maximizers,
      `MooreDensity.cell_prime_square,
      `MooreDensity.class_faithful,
      `MooreDensity.faithful_density,
      `MooreDensity.DetBox.Wide.whole_classes,
      `MooreDensity.DetBox.Wide.whole_two,
      `MooreDensity.DetBox.Wide.whole_zero_one,
      `MooreDensity.DetBox.Wide.whole_zero_one_orders,
      `MooreDensity.DetBox.Wide.whole_zero_one_real,
      `MooreDensity.DetBox.Wide.small_tail,
      `MooreDensity.DetBox.Wide.orientation_bound,
      `MooreDensity.DetBox.all_linear,
      `MooreDensity.DetBox.Full.full_bracket,
      `MooreDensity.DetBox.Full.reciprocal_bracket,
      `MooreDensity.DetBox.Full.density_345,
      `MooreDensity.DetBox.typical,
      `MooreDensity.DetBox.one_two,
      `MooreDensity.DetBox.atypical_zero,
      `MooreDensity.DetBox.short_tiny,
      `MooreDensity.DetBox.short_decay,
      `MooreDensity.DetBox.sorted_maximum,
      `MooreDensity.DetBox.nonplane_overshoot,
      `MooreDensity.DetBox.Euclid.balanced,
      `MooreDensity.DetBox.frequency,
      `MooreDensity.DetBox.own_gap,
      `MooreDensity.DetBox.varying_gap,
      `MooreDensity.own_density,
      `MooreDensity.own_log_sq,
      `MooreDensity.gap_frequency,
      `MooreDensity.gap_density,
      `MooreDensity.three_density,
      `MooreDensity.candidate_density,
      `MooreDensity.square_variation,
      `MooreDensity.jump_law,
      `MooreDensity.fixed_reduction,
      `MooreDensity.clean_density,
      `MooreGeometry.upper_jump,`MooreDensity.upper_gap,
      `MooreDensity.rho_three_lower,
      `MooreDensity.large_jump_upper,
      `MooreDensity.square_class_upper,
      `MooreDensity.almost_all_window,
      `MooreDensity.artin_product,
      `MooreDensity.dichotomy_density,
      `MooreDensity.dichotomy_density_gt,
      `MooreDensity.jump_tail,
      `MooreDensity.almost_all_restricted,
      `MooreDensity.Restricted.dichotomy,
      `MooreDensity.sorted_top,
      `MooreDensity.sorted_never,
      `MooreDensity.sparse_failure,
      `MooreDensity.uniform_box,
      `MooreDensity.outside_exceptions,
      `SharpMoore.General.equality_iff,
      `SharpMoore.General.design_iff] do
    unless (kernel.find? goal).any (fun ci => ci matches .thmInfo _) do
      throw (IO.userError s!"Missing theorem {goal}")
  IO.println s!"Verified {ids.length} modules and {count} logical declarations. Skipped {skipped} compiler entries."
