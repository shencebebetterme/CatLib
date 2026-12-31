/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:36:11 +08:00
-/
import CatLib.FusionCategory.Frobenius.FunctionLayer
import Lean.Util.CollectAxioms

/-! Regression tests for common covers and their rings of complex functions. -/

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Travel.realize, ``Travel.joint, ``relative_view,
      ``Labels.refine, ``Refinement.ordered_cover, ``FreeAction.domain,
      ``PointModel.free, ``PointModel.domain, ``Refinement.faithful,
      ``Refinement.restrict_layer] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
