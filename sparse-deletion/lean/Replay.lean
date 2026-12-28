import Lean
import Lean.Replay

open Lean

/-- Load only the external imports. Inject the declarations of all listed
modules via the Lean 4.8 kernel's standard replay path. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map Name.mkSimple
  let mut base : Array Import := #[]
  let mut decls : HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut theorems := 0
  for n in names do
    let (mod, _) ← readModuleData (← findOLean n)
    for imp in mod.imports do
      if !(names.contains imp.module) && !(base.any (·.module == imp.module)) then
        base := base.push imp
    for ci in mod.constants do
      if let .thmInfo _ := ci then
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Skipped theorem {ci.name}")
        theorems := theorems + 1
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
      decls := decls.insert ci.name ci
  let init ← importModules base {} 0
  let env ← Environment.replay decls init
  for (n, ci) in decls.toList do
    if !ci.isUnsafe && !ci.isPartial && !(env.contains n) then
      throw (IO.userError s!"Missing after kernel replay: {n}")
  IO.println s!"kernel replay successful ({names.length} modules, {decls.size} constants, {skipped} unsafe or partial skipped, {theorems} theorem constants checked)"
