import Lean.CoreM
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let aux := "MO239499.Coeff49.mul._unsafe_rec".toName
  let mut total := 0
  let mut bodies := 0
  let mut helpers := 0
  for item in args do
    let parts ← readModuleDataParts #[← findOLean item.toName]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"Missing {item}"
    for c in data.constants do
      if c.name == aux then
        unless c.isPartial && !c.isUnsafe && item == "MO239499Five" do
          throw <| IO.userError "Unexpected definition of the compiler helper"
        helpers := helpers + 1
        continue
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unexpected {c.name}"
      if (c.type.find? (fun e => e.isConstOf aux)).isSome then
        throw <| IO.userError s!"Reference in type of {c.name}"
      total := total + 1
      if let some v := c.value? (allowOpaque := true) then
        if (v.find? (fun e => e.isConstOf aux)).isSome then
          throw <| IO.userError s!"Reference in value of {c.name}"
        bodies := bodies + 1
  unless helpers == 1 do throw <| IO.userError "Expected one compiler helper"
  IO.println s!"Checked {total} types and {bodies} bodies. None references {aux}."
