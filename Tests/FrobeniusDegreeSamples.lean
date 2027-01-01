/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:55:24 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.DegreeSamples
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``Bounded.separate, ``Bounded.finite_samples, ``finite_of_projective,
      ``integral_of_finite, ``finite_of_transports, ``ThreePointSystem.finite_of_bounded,
      ``ThreePointSystem.trace_of_bounded] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
