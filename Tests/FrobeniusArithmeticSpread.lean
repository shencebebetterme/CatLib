/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:36:29 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticSpread
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``simple_root, ``independent_coordinates, ``frame,
      ``Frame.unique, ``fixed_curve, ``chain_up,
      ``dimension, ``jacobson_int, ``finite_field,
      ``strict, ``not_closed, ``closed_model,
      ``completed_surjective, ``completion_noetherian, ``horizontal,
      ``complete_model, ``varying, ``spread] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
