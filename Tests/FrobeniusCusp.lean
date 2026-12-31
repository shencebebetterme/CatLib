/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:27:09 +08:00
-/
import CatLib.FusionCategory.Frobenius.CuspComplement
import Lean.Util.CollectAxioms

/-! Kummer coordinates, tame covers and the choice of cusp Frobenius. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``constants.divisor, ``constants.all_residues, ``stationary.lead,
      ``separator, ``dominant, ``orbit_trace,
      ``horizontal_scales, ``tame_root, ``layer,
      ``multiple, ``Cusp.center, ``Acts.stable,
      ``match_away, ``CenterAt.remove, ``Layer.prescribed,
      ``Layer.off] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
