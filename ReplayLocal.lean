import Lean.CoreM
import Lean.Replay

/-!
Replay the linked project declarations in one kernel environment.
The only imports in the starting environment are the external libraries.
Run separately from the proof with the modules listed in verification.json.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  if modules.isEmpty then throw <| IO.userError "Provide the local proof modules"
  let mut externalImports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let aux := "MO239499.Coeff49.mul._unsafe_rec".toName
  let mut copies := 0
  for m in modules do
    let f ← findOLean m
    let parts ← readModuleDataParts #[f]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"No data in {m}"
    for dep in data.imports do
      if !modules.contains dep.module && !externalImports.any (fun i => i.module == dep.module) then
        externalImports := externalImports.push dep
    for c in data.constants do
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Local axiom {c.name}"
      if c.isUnsafe || c.isPartial then
        unless c.isPartial && !c.isUnsafe && c.name == aux && m == "MO239499Five".toName do
          throw <| IO.userError s!"Unexpected partial or unsafe declaration {c.name}"
        skipped := skipped + 1
        continue
      if let some prev := decls[c.name]? then
        match prev, c with
        | .thmInfo a, .thmInfo b =>
          unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
            throw <| IO.userError s!"Conflicting proofs for {c.name}"
          copies := copies + 1
        | _, _ => throw <| IO.userError s!"Duplicate non-theorem {c.name}"
      else
        decls := decls.insert c.name c
  unless skipped == 1 && !decls.contains aux && decls.contains "MO239499.Coeff49.mul".toName do
    throw <| IO.userError "Expected one generated runtime helper and its separate logical function"
  let env ← importModules externalImports {} 0
  if env.contains aux then throw <| IO.userError "Unexpected helper in external libraries"
  -- Lean.Replay already checks shared theorem signatures against the imports.
  -- Replay their local proof terms under fresh names as an additional check.
  let mut shared : Std.HashMap Name ConstantInfo := {}
  for (n, c) in decls.toList do
    if env.contains n then
      let .thmInfo t := c | throw <| IO.userError s!"Shared non-theorem {n}"
      let freshName := Name.str n "_localReplay"
      if env.contains freshName || decls.contains freshName then
        throw <| IO.userError s!"Replay name collision for {n}"
      shared := shared.insert freshName (.thmInfo { t with name := freshName, all := [freshName] })
  let base ← env.replay decls
  let result ← base.replay shared
  -- Kernel replay adds declarations directly to the kernel environment.
  let kernel := result.toKernelEnv
  if (kernel.find? aux).isSome then throw <| IO.userError "Compiler helper entered kernel"
  unless (kernel.find? "MO239499.Coeff49.mul".toName).isSome do
    throw <| IO.userError "Logical mul missing"
  for (n, _) in shared.toList do
    unless (kernel.find? n).isSome do throw <| IO.userError s!"Missing local proof of {n}"
  let mut checked := 0
  for (n, _) in decls.toList do
    if !(kernel.find? n).isSome then throw <| IO.userError s!"Missing replayed declaration {n}"
    checked := checked + 1
  -- Check every local declaration above, then the exact 50 named audit targets.
  unless modules == ["MO239499Five".toName] && checked == 3639 do
    throw <| IO.userError "Unexpected proof module or declaration count"
  for s in [
    "MO239499.At13.Descent.bound",
    "MO239499.At13.Cover.unit_cover",
    "MO239499.Retro.seven_count",
    "MO239499.Retro.seven_or_bound",
    "MO239499.Retro.exceptional_seven",
    "MO239499.At13.descent_bound",
    "MO239499.At13.five_of_square",
    "MO239499.Retro.seven_or_bound_unconditional",
    "MO239499.Retro.exceptional_seven_unconditional",
    "MO239499.Split217.eight_classes",
    "MO239499.Split217.five_dvd_of_pair",
    "MO239499.Split217.SmallIdeals.representative",
    "MO239499.Split217.PrimeNorm.divisor_power",
    "MO239499.Split217.PrimeNorm.test_iff",
    "MO239499.Split217.CubeTable.complete",
    "MO239499.Split217.CubeTable.witness",
    "MO239499.Split217.Certified.ker_cube",
    "MO239499.Split217.Certified.generator",
    "MO239499.Split217.Certified.prime_norm_test",
    "MO239499.Split217.Certified.class_cube",
    "MO239499.Split217.Certified.upper",
    "MO239499.Split217.Certified.five_dvd",
    "MO239499.Retro.six_count",
    "MO239499.Retro.keep_six",
    "MO239499.Retro.six_or_bound",
    "MO239499.Retro.exceptional_six",
    "MO239499.Retro.six_or_bound_unconditional",
    "MO239499.Retro.exceptional_six_unconditional",
    "MO239499.At49.Norm.class_eq_iff_field",
    "MO239499.At49.FourBound.cover",
    "MO239499.At49.FourBound.subset_four",
    "MO239499.At49.FourBound.at_most_four",
    "MO239499.At49.Three.eight_classes",
    "MO239499.At49.Three.factor_of_bound",
    "MO239499.At49.Halve.halve",
    "MO239499.At49.Chord.product",
    "MO239499.At49.Chord.cl_eq",
    "MO239499.At49.Count.representative",
    "MO239499.At49.Count.inject_affine",
    "MO239499.At49.Count.upper",
    "MO239499.At49.Count.last_factor",
    "MO239499.Retro.five_count",
    "MO239499.Retro.factor49",
    "MO239499.Retro.keep_five",
    "MO239499.Retro.five_or_bound",
    "MO239499.Retro.exceptional_five",
    "MO239499.Retro.normalized_259",
    "MO239499.Retro.five_or_bound_unconditional",
    "MO239499.Retro.exceptional_five_unconditional",
    "MO239499.Retro.normalized_259_unconditional"] do
    unless decls.contains s.toName && (kernel.find? s.toName).isSome do
      throw <| IO.userError s!"Missing local audit target {s}"
  IO.println s!"Kernel replay passed for {checked} declarations from {modules.length} local module."
  IO.println s!"Merged {copies} repeated theorem entries with identical types and proofs."
  IO.println s!"Local proofs replayed separately under fresh names due to overlap with the libraries: {shared.size}."
  IO.println s!"No local axioms. Excluded {skipped} compiler helper: {aux}. The logical mul and every local proof were replayed without it."
