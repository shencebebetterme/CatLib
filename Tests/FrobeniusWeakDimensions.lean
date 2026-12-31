/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:35:47 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiWeakDimensions
import Lean.Util.CollectAxioms

/-! Weak integrality and based rings over arbitrary algebraically closed fields of characteristic zero -/

open CatLib.Frobenius

open Lean in
run_cmd do
  for name in [``Fields.character_integral, ``Fields.NormDivisibility.isaacs, ``Fields.weak_dimension,
      ``Fields.based_ring, ``Fields.degree_dvd, ``Fields.based_degree_dvd,
      ``Fields.quasi_degree] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
