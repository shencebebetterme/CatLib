/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:24:20 +08:00
-/
import CatLib.FusionCategory.Frobenius.CyclicImage
import Lean.Util.CollectAxioms

/-! Faithful image and change of arithmetic quotient. -/

open CatLib.Frobenius.External.Companion.Weights

open Lean in
run_cmd do
  for name in [``Vanish.quotient, ``norm_inverse_twist, ``same_of_radii,
      ``faithful, ``geom_range, ``cyclic_image,
      ``geometric_image] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
