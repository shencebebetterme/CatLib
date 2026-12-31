/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:57:29 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.TracePowers
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``CuspPowers.peripheral, ``normalize_det, ``Coefficients.finite_det,
      ``Coefficients.trace_closed, ``simple_factors, ``LineAction.trace,
      ``SimpleTrace.series, ``SimpleTrace.fixed, ``SimpleTrace.fixed_pair] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
