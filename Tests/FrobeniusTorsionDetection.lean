/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:14:30 +08:00
-/
import CatLib.FusionCategory.Frobenius.TorsionDetection
import Lean.Util.CollectAxioms

/-! Torsion points and specialization of boundary tests. -/

open CatLib.Frobenius.Growth.Torus

open Lean in
run_cmd do
  for name in [``continue_hom, ``character_separates, ``independent_characters,
      ``normalize_injective, ``remove_initial, ``domain,
      ``orbit_injective, ``points_injective, ``simultaneous,
      ``expanding_point, ``expanding_specialization, ``rank_open,
      ``nullity_open, ``image_open, ``transfer,
      ``exists_reader, ``Reader.detects, ``detection_transfer,
      ``fan_iff, ``torsion_fan] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
