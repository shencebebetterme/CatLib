/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:49:31 +08:00
-/
import CatLib.FusionCategory.Frobenius.SheetCriterion
import Lean.Util.CollectAxioms

/-! Purity tests on the sheets of a finite cover. -/

open CatLib.Frobenius.Pencil

open Lean in
run_cmd do
  for name in [``Chart.Compatible.power, ``Chart.finite_order, ``Chart.continuous,
      ``Chart.spanning, ``Chart.diagonal_action, ``Chart.descends,
      ``Chart.of_lower, ``Chart.Compatible.splitting] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
