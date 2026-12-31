/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:26:09 +08:00
-/
import CatLib.FusionCategory.Frobenius.ReducedCurveInertia
import Lean.Util.CollectAxioms

/-! Regression tests for inertia on a reduced refinement. -/

open CatLib.Frobenius.External.Companion.Specialization
open Detectors Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Frame.pure, ``PureExtension.local_point, ``LocalPoint.equivariant,
      ``Frame.deck_injective, ``Frame.reduction_onto, ``Frame.reduction_op,
      ``center_integral, ``center_equivariant, ``Frame.center_chart,
      ``Tame.order, ``Frame.curve_orders] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
