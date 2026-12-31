/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:00:48 +08:00
-/
import CatLib.FusionCategory.Frobenius.ConnectedReduction
import Lean.Util.CollectAxioms

/-! Regression tests for connected reduction on the configuration charts. -/

open CatLib.Frobenius.External.Companion.Specialization
open Mixed Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Gauss.best, ``Growth.polynomial, ``Moderate.lift,
      ``Gauss.approximation, ``integral_degree, ``Arrangement.bounded_chart,
      ``Tame.growth, ``Tame.functions, ``Gauss.solves,
      ``Gauss.zero, ``Gauss.closed, ``Binary.constant,
      ``Tame.no_split, ``Tame.stable, ``Tame.preserves] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
