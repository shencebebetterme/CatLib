/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 22:14:16 +08:00
-/
import CatLib
import Lean.Util.CollectAxioms

/-! Check axiom dependencies of declarations exported by CatLib modules
in the import closure of `import CatLib`. Run after `lake build +CatLib`. -/

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`CatLib).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      unless (env.find? name).isSome do continue
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} from {mod} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No CatLib declarations found"
  logInfo m!"Checked {count} exported declarations across {modules} CatLib modules."
