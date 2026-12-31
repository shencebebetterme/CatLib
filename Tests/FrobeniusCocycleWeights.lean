/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:47:11 +08:00
-/
import CatLib.FusionCategory.Frobenius.CocycleWeights
import Lean.Util.CollectAxioms

/-! The weight gap for linear families on ordered configurations. -/

open CatLib.Frobenius.Growth CatLib.Frobenius

open Lean in
run_cmd do
  for name in [``External.Companion.avoids_of_primary, ``Pencil.Chart.suitable_of_primary, ``Family.principal,
      ``Spectrum.outer_diff, ``Spectrum.disjoint_map, ``Family.on_space,
      ``Association.Testing.principal, ``Association.Testing.present, ``Association.space_finite] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
