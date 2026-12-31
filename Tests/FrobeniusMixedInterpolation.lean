/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:52:59 +08:00
-/
import CatLib.FusionCategory.Frobenius.AbelianInterpolation
import Lean.Util.CollectAxioms

/-! Axiom audit for synchronized interpolation and tensor products. -/

open CatLib.Frobenius.Growth.Torus

open Lean in
run_cmd do
  for name in [``positive_multiple, ``Phase.multiple, ``ExpandsOver.multiple,
      ``tensor_returns, ``tensor_cont, ``tensor_recurrent,
      ``tensor_good, ``tensor_varies, ``Summand.semi,
      ``Summand.detection, ``Summand.fan, ``Summand.chambers,
      ``translated_tensor, ``mixed_orbit, ``of_diagonal,
      ``mixed_at, ``mixed, ``recurrent,
      ``Interpolation.fan, ``Interpolable.fan, ``mixed_fan,
      ``summand_fan, ``trace_test, ``generic_semi,
      ``Interpolation.semi, ``Interpolable.semi, ``common_place,
      ``common_action, ``Diagonal.interpolable_at, ``VirtuallyAbelian.interpolable,
      ``finite_interpolable] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
