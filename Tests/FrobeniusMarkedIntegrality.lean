/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:13:12 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedIntegrality
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion

open Lean in
run_cmd do
  for name in [``operator_of_continuous, ``arithmetic_of_continuous, ``adicCocycles.ExactAt.of_power,
      ``MarkedAction.power, ``LocalRigid.precomp, ``MarkedRigid.precomp,
      ``OnCovers.marked_iff, ``fixed_from_finite, ``MarkedRigid.fixed,
      ``marked_trace_field, ``marked_places, ``OnCovers.marked_source,
      ``MarkedTests.matches, ``MarkedInput.bound, ``MarkedInput.integral,
      ``marked_configuration, ``esnaultGroechenig_of_marked] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
