/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:01:36 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.TraceTower
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``TowerFor.mono, ``TowerFor.ordered, ``TowerFor.three_point,
      ``TowerFor.traces] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
