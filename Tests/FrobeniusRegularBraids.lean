/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:56:15 +08:00
-/
import CatLib.FusionCategory.Frobenius.RegularBraidSplitting
import Lean.Util.CollectAxioms

/-! Regression tests for the regular algebra of a three-strand block. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Candidate.coeff_pentagon, ``Tree.padded_mul, ``Tree.padded_expand,
      ``Tree.action_continuous, ``Tree.forward_twisted, ``Tree.reverse_twisted,
      ``Tree.modified_coordinates, ``Tree.realizes, ``Cable.first_period,
      ``Cable.second_period, ``Cable.inverse_channel, ``Tree.pair,
      ``Tree.channel_form, ``Tree.atPlace, ``Tree.regular] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
