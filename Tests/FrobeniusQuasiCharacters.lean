/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:38:36 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.TwistCharacters
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``GenericPoint.embedding, ``GenericPoint.constant, ``Action.parabolic,
      ``GenericPoint.nilpotent, ``GenericPoint.traces, ``finite_character_range,
      ``parabolic_conjugates, ``uniform_quasi_period, ``quasiFamily_finite] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
