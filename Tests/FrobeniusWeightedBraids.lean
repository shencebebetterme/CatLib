/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:42:27 +08:00
-/
import CatLib.FusionCategory.Frobenius.WeightedBraidSplitting
import CatLib.FusionCategory.Frobenius.Corollary13
import Lean.Util.CollectAxioms

/-! All braid degrees from weighted actions, and Corollary 1.3 from Proposition 4.1. -/

open CatLib.Frobenius.Growth CatLib.Frobenius

open Lean in
run_cmd do
  for name in [``pure_splitting, ``pure_braids, ``uniform_lattices,
      ``Palcoux.corollary13_basedRing_of_proposition41, ``Palcoux.corollary13_quasiHopf_of_proposition41] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
