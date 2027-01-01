/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:29:51 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticCuts
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``Coefficients.integral_eigenvalue, ``Coefficients.integral_normalizer, ``dominating_basis,
      ``Coefficients.lattice, ``cut_finite, ``Bounded.cut,
      ``Coefficients.weil, ``extend_closed_periodic, ``cut_separates,
      ``WeilMatrices.finite_lift, ``series_separated, ``ThreePointSystem.cuts,
      ``ArithmeticCuts.unramified, ``ArithmeticCuts.finite, ``ArithmeticCuts.weil] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
