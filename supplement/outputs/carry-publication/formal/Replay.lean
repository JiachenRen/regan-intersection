import Lean.Replay

open Lean

/-- Replay all local proofs over an environment containing only their
external dependencies. Unsafe compiler specializations are skipped by
Lean.Environment.replay. Every theorem must be present in the result. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.map Name.mkSimple
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  for md in modules do
    let (data, _) ← readModuleData (← findOLean md)
    for i in data.imports do
      if !modules.contains i.module then imports := imports.push i
    for ci in data.constants do
      if let .thmInfo _ := ci then
        if ci.isUnsafe || ci.isPartial || constants.contains ci.name then
          throw <| IO.userError s!"unexpected theorem {ci.name}"
        thms := thms.push ci.name
      constants := constants.insert ci.name ci
  let env ← importModules imports {}
  for n in modules do
    if (env.getModuleIdx? n).isSome then
      throw <| IO.userError s!"local module in replay base {n}"
  for n in thms do
    if env.contains n then throw <| IO.userError s!"theorem already in base {n}"
  let checked ← Environment.replay constants env
  for n in thms do
    let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"missing theorem {n}"
  IO.println s!"Kernel replay passed for {thms.size} theorems from {modules.length} local modules."
