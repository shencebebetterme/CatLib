/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:45:55 +08:00
-/
import CatLib.FusionCategory.Frobenius.PentagonNeighbourhood
import CatLib.FusionCategory.Frobenius.UniformTwistPlace
import Lean.Util.CollectAxioms

/-! Regression tests for the gauge neighbourhood and bounded places. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``polynomial_continuous, ``RealizesWords.nearby, ``WeightedPentagons.regular,
      ``BoundedPlace.embed, ``BoundedPlace.polynomial, ``BoundedPlace.of_monic,
      ``BoundedPlace.eventually, ``BoundedPlace.finite, ``test_algebra,
      ``extend_algebra, ``bounded_two, ``Cable.free_intertwines,
      ``Cable.profinite_intertwines, ``Cable.natural_letters, ``Cable.dominating,
      ``Cable.Dominates.frame, ``Cable.all_bounded] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
