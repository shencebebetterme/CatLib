/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:28:20 +08:00
-/
import CatLib.FusionCategory.Frobenius.UniformDiagonal
import Lean.Util.CollectAxioms

/-! Check bounds at a family of places and simultaneous sections on all marked diagonals. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Cable.action_bounds, ``Cable.at_common_place, ``Cable.adjustment_bounds,
      ``Cable.adjusted_action, ``Cable.preparation_bounds, ``Cable.prepared,
      ``OrderedWeights.pentagons, ``Association.recurrent_sections, ``Association.diagonal_recurrent,
      ``Association.AllRecurrent.diagonal, ``Association.uniform_diagonal] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
