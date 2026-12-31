/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:11:22 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.ClosedPointTest
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``constants_in_lattice, ``Bounded.closed_constants, ``Coefficients.projective_trace,
      ``Coefficients.dense_trace, ``trace_of_dense, ``ThreePointSystem.decompose,
      ``ThreePointSystem.integral_det, ``ThreePointSystem.geometric_trace, ``PointTraces.simple] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
