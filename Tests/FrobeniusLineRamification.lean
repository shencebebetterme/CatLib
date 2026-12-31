/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:38:32 +08:00
-/
import CatLib.FusionCategory.Frobenius.LineRamification
import Lean.Util.CollectAxioms

/-! Gauss connectedness and Kummer charts at the three marked points. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``chart_of_roots, ``Covered.stable, ``Coord.gauss,
      ``chart_params, ``Layer.tests, ``Layer.covered,
      ``Layer.stable, ``Layer.free] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
