/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:44:42 +08:00
-/
import CatLib.FusionCategory.Frobenius.IntegralPieces
import CatLib.FusionCategory.Frobenius.WittScales
import Lean.Util.CollectAxioms

/-! Regression tests for lifting characteristic functions through root charts. -/

open CatLib.Frobenius.External.Companion.Specialization
open Mixed Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``reduced_normal, ``approximate, ``Gauss.propagate,
      ``dual, ``Tests.trace_residue, ``Tests.lift_indicator,
      ``separate, ``improve, ``Near.lift,
      ``Tame.lifting, ``Gauss.cofinal, ``wit_cofinal,
      ``wit_equiv] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
