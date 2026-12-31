/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:38:53 +08:00
-/
import CatLib.FusionCategory.Frobenius.SplittingByGauges
import Lean.Util.CollectAxioms

/-! Regression tests for simultaneous splitting via both changes of tree. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Regular.span, ``Regular.generated, ``Regular.left_spanning,
      ``Regular.right_spanning, ``Regular.left_continuous, ``Regular.right_continuous,
      ``Regular.restrict, ``Regular.intertwines, ``Regular.bounds,
      ``image_lower, ``lower_image, ``Regular.upper,
      ``Regular.two_frames, ``Regular.right_commutes, ``left_mask,
      ``Channels.commutes, ``Channels.le, ``AtPlace.residual,
      ``regular_splitting, ``WeightedPentagons.split] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
