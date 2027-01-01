/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:40:16 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.CutCoefficients
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``normalized_det, ``normalized_charpoly, ``normalized_charpoly_map,
      ``ArithmeticCuts.polynomial_val, ``ArithmeticCuts.normalized_cut, ``ArithmeticCuts.open_kernel,
      ``ArithmeticCuts.unramified_normalized, ``ArithmeticCuts.tame, ``cut_nontrivial,
      ``cut_local_ring, ``cut_characteristic, ``series_integral,
      ``series_root] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
