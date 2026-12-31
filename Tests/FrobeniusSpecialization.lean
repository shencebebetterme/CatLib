/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:08:34 +08:00
-/
import CatLib.FusionCategory.Frobenius.ConfigurationLifting
import CatLib.FusionCategory.Frobenius.PowerLifting
import Lean.Util.CollectAxioms

/-! Regression tests for specialization and the finite comparison criterion. -/

open CatLib.Frobenius.External.Companion.Specialization

open Lean in
run_cmd do
  for name in [``Axis.PartialMap.full_regular, ``Axis.torus_interior, ``Axis.specialized_roots,
      ``Axis.point_power, ``Axis.admissible, ``Axis.chart_free,
      ``Axis.configuration_layer, ``Images.Gives.factor, ``Images.onCovers,
      ``Images.covers_of_finite, ``Images.relative_order, ``Images.power_covers] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
