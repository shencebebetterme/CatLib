/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:49:20 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.ConjugatePower
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``Coefficients.finite, ``Coefficients.periodic, ``finite_of_traces,
      ``finite_of_algebraic, ``Binary.matrices_finite, ``Binary.low_rank,
      ``spectral_torsion, ``conjugate_power] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
