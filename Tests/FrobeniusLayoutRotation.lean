/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:25:36 +08:00
-/
import CatLib.FusionCategory.Frobenius.LayoutRotation
import Lean.Util.CollectAxioms

/-! Evaluation of cabled rotations in marked tensor layouts. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Cable.marked_arrange, ``Cable.Moves.front, ``Cable.Moves.apply,
      ``Cable.Displays.profinite, ``Cable.drop_twists, ``Cable.Positioned.first_crossing,
      ``Cable.Positioned.second_crossing, ``Cable.rotation_operator, ``Cable.rotate] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
