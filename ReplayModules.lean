import Lean.CoreM
import Lean.Replay

/-!
Recheck the named modules over their previously compiled imports.
The runner covers all of the new modules and checks the five-pair
dependency separately with ReplayLocal.lean.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  if modules.isEmpty then throw <| IO.userError "Provide the local proof modules"
  let mut externalImports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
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
        throw <| IO.userError s!"Unexpected partial or unsafe declaration {c.name}"
      if let some prev := decls[c.name]? then
        match prev, c with
        | .thmInfo a, .thmInfo b =>
          unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
            throw <| IO.userError s!"Conflicting proofs for {c.name}"
          copies := copies + 1
        | _, _ => throw <| IO.userError s!"Duplicate non-theorem {c.name}"
      else
        decls := decls.insert c.name c
  let env ← importModules externalImports {} 0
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
  for (n, _) in shared.toList do
    unless (kernel.find? n).isSome do throw <| IO.userError s!"Missing local proof of {n}"
  let mut checked := 0
  for (n, _) in decls.toList do
    if !(kernel.find? n).isSome then throw <| IO.userError s!"Missing replayed declaration {n}"
    checked := checked + 1
  IO.println s!"Kernel replay passed for {checked} declarations from {modules.length} local modules."
  IO.println s!"Merged {copies} repeated theorem entries with identical types and proofs."
  IO.println s!"Also replayed {shared.size} theorem proofs shared with the libraries under fresh names."
  IO.println "No local axioms, unsafe or partial definitions in these modules."
