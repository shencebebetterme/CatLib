/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:04:36 +08:00
-/
import CatLib.FusionCategory.Frobenius.ThreeStrandWeights
import Lean.Util.CollectAxioms

/-! Three-strand semisimplicity from weighted pentagons. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``discrete_split, ``Cable.repeated, ``Tree.row_intertwines,
      ``Tree.line_splitting, ``Cable.square_letters, ``Cable.transport,
      ``Cable.simple_line_iso, ``Cable.mixed_of_presentation, ``Cable.mixed_splitting,
      ``adjoin_central, ``Cable.adjacent_val, ``Cable.pair_comparison,
      ``Cable.pair_split, ``WeightedPentagons.three, ``WeightedPentagons.center] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
