/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:55:23 +08:00
-/
import CatLib.FusionCategory.Frobenius.LayerRatios
import Lean.Util.CollectAxioms

/-! Regression tests for the horizontal ramification bounds on root charts. -/

open CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Spanning.bijective, ``Spanning.independent, ``around_split,
      ``counter_order, ``Pencil.ratio, ``Pencil.horizontal,
      ``Orders.pencil, ``Refinement.Controlled.closed, ``layer_orders,
      ``Refinement.Controlled.samples, ``Refinement.FieldData.axis, ``lifted_axes] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
