/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:10:18 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedInertia.DiskInertia
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``geometric_shift, ``CoeffStep.symm, ``CoeffStep.form_fixed,
      ``CoeffStep.ratio_fixed, ``CoeffStep.base, ``CoeffStep.regular,
      ``CoeffStep.conjugated, ``CoeffStep.transport, ``CoeffStep.root_power,
      ``CoeffStep.phase_power, ``CoeffStep.conjugate_power, ``commutes_with_shift,
      ``ordered_step, ``loop_conj, ``MarkedLevels.cyclotomic,
      ``numbered_invariant, ``TurnModel.trivial, ``TurnModel.twist,
      ``TurnModel.marked] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
