import Lean.Replay

/-! Replay all project declarations reachable from the final theorems into
a kernel environment containing only external dependencies. -/
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← IO.FS.realPath ".lake/build/lib/lean"
  Lean.withImportModules #[{module := `ECSolve.PaperSphereFields}] {} fun env => do
    let mut deps : Array Import := #[]
    let mut localModules := 0
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for m in env.header.modules, data in env.header.moduleData do
      let path ← IO.FS.realPath (← findOLean m.module)
      if path.toString.startsWith (project.toString ++ "/") then
        localModules := localModules + 1
        for c in data.constants do
          cs := cs.insert c.name c
      else
        deps := deps.push { module := m.module }
    let goal := `ECSolve.FineDigits.Sphere.Binary.end_to_end
    let fields := `ECSolve.FineDigits.Sphere.Binary.all_fields
    unless cs.contains goal && cs.contains fields do
      throw <| IO.userError "The final theorems were not found in the local modules."
    Lean.withImportModules deps {} fun base => do
      let mut fresh := cs
      for (n, c) in cs do
        if let some prior := base.find? n then
          -- Shared automatically generated declarations can occur in
          -- multiple modules. Accept only exact duplicates.
          unless c == prior && n != goal && n != fields do
            throw <| IO.userError s!"Conflicting declaration in base environment: {n}"
          fresh := fresh.erase n
      let checked ← base.toKernelEnv.replay fresh
      for n in [goal, fields] do
        unless (checked.find? n).isSome do
          throw <| IO.userError s!"Missing replayed declaration: {n}"
      IO.println s!"Kernel replay passed for {localModules} project modules including {goal} and {fields}."
