/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:06:43 +08:00
-/
import CatLib.FusionCategory.Frobenius.DiagonalQuotient
import Lean.Util.CollectAxioms

/-! Regression tests for projective coordinates and the tame charts. -/

open CatLib.Frobenius.External.Companion.Specialization.Arrangement

open Lean in
run_cmd do
  for name in [``chart, ``every, ``Greedy.exists_flag,
      ``Flag.generates, ``Flag.lift_units, ``frames,
      ``opens, ``Flag.independent, ``Flag.ordinary_parameters,
      ``Flag.root_parameters, ``Parameters.localization,
      ``Normal.finite, ``cover, ``Parameters.coordinates, ``NoInertia.coordinates,
      ``Layer.cross, ``Layer.lift_cover, ``Layer.lift_base, ``Layer.free_lift,
      ``Diagonal.field_eq, ``Diagonal.flags, ``Diagonal.data, ``Diagonal.witt_parameters,
      ``Parameters.smooth, ``Parameters.locally, ``Diagonal.config,
      ``Layer.change_chart, ``Layer.Algebraized.kernel, ``Diagonal.action_kernel,
      ``Diagonal.marking, ``Diagonal.marked_monodromy] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
