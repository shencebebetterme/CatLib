/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:20:44 +08:00
-/
import CatLib.FusionCategory.Frobenius.AdjustedFolds
import Lean.Util.CollectAxioms

/-! Naturality, transport, and a common coefficient place. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Tree.modified_assoc, ``Tree.in_orbit, ``Tree.eventually_adjustment,
      ``Cable.square_profinite, ``Cable.Adjustment.transfer, ``Cable.ofSlides,
      ``Cable.adjusted_action, ``Cable.Adjustment.join_rotation] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
