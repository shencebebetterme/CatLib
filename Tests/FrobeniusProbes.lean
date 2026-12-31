/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:36:17 +08:00
-/
import CatLib.FusionCategory.Frobenius.PoleProbes
import Lean.Util.CollectAxioms

/-! Regression tests for ramification and integral Frobenius expansions. -/

open CatLib.Frobenius.External.Companion.Specialization.Axis

open Lean in
run_cmd do
  for name in [``Parameter.bound, ``Parameter.coefficients, ``Splits.expanded,
      ``expansion, ``noetherian, ``fixed_of_expansion,
      ``Splits.noInertia, ``axis_test, ``pole_test,
      ``PartialMap.integral, ``symmetric_bound, ``conjugates,
      ``Probe.bound, ``Probes.integral, ``Probes.splits,
      ``Probes.noInertia] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
