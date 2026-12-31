/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:43:12 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedDecomposition
import Lean.Util.CollectAxioms

/-! Cofinal marked covers and the vertical decomposition group. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``refine_exponent, ``Refined.restrict, ``induced,
      ``character, ``Tower.stage, ``Stage.root,
      ``available.fraction, ``conjugate_places, ``conjugate_rings,
      ``Slice.detects, ``Slice.inertia_lift, ``Slice.unram,
      ``Slice.model, ``Slice.preserves, ``Model.finite_lift,
      ``Model.onto, ``Model.unramified] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
