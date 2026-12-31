/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:59:11 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.DeformTests
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``regular_ss, ``regular_summand, ``Framed.expansion,
      ``word_basis, ``framed_summand, ``Framed.gram_unit,
      ``generator_action, ``eval_discriminant, ``Equations.based,
      ``Equations.encode_lift, ``Criterion.bad_stable, ``Criterion.deform,
      ``Failure.point] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
