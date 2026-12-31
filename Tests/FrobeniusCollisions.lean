/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:50:54 +08:00
-/
import CatLib.FusionCategory.Frobenius.ShrinkingInertia
import Lean.Util.CollectAxioms

/-! Regression tests for specializing the monodromy of a shrinking loop. -/

open CatLib.Frobenius.External.Companion.Specialization
open CatLib.Frobenius.External.Companion.Specialization.Arrangement

open Lean in
run_cmd do
  for name in [``Shrinking.bounded_root, ``Shrinking.same_limit, ``Shrinking.restriction,
      ``Layer.power, ``Layer.Algebraized.limit_inertia, ``Diagonal.interior,
      ``Diagonal.base_limits, ``Travel.Moves.along, ``Travel.record_power,
      ``Diagonal.Labels.reading, ``Diagonal.specializes, ``Diagonal.bounded_reading] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
