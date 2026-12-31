/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:21:52 +08:00
-/
import CatLib.FusionCategory.Frobenius.ExpandingAction
import Lean.Util.CollectAxioms

/-! Strict growth and characters on finite covers. -/

open CatLib.Frobenius.Growth.Torus

open Lean in
run_cmd do
  for name in [``compact_power, ``common_power, ``positive_coefficients,
      ``expanding_powers, ``solve_step, ``positive_steps,
      ``strictly_below, ``inverse_expands, ``cocycle_power,
      ``forward, ``kernel_weights, ``perm_cont,
      ``LocalCharacter.induce, ``expands_of_kernel, ``expanding_action] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
