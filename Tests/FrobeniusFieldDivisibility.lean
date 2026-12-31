/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:58:21 +08:00
-/
import CatLib.FusionCategory.Frobenius.PivotalDivisibility
import Lean.Util.CollectAxioms

/-! Test the change of field in Theorem 1.1. -/

open CatLib.Frobenius.Fields

open Lean in
run_cmd do
  for name in [``NormDivisibility.simple, ``NormDivisibility.root, ``quotient_iff,
      ``presentation_iff, ``transport_iff, ``trace_map,
      ``CatLib.Frobenius.Fields.norm_map, ``monoidal_iff, ``equivalence_iff,
      ``norm_line, ``recoupling_iff, ``small_of_complex,
      ``resized_of_complex, ``of_complex, ``slope_torsion,
      ``NormDivisibility.pivotal] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
