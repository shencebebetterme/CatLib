/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:24:02 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.TameLevels
import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedLimits
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion
open Affine.OpenChart Specialization.Images

open Lean in
run_cmd do
  for name in [``tame_kill, ``tame_covers, ``factor_tame,
      ``TameAction.onto, ``TameAction.tame, ``TameAction.descend,
      ``TameAction.transfer_power, ``tame_shift, ``tame_full,
      ``power_projection, ``tame_bounded, ``covers_with_markings,
      ``away_exponent, ``relative_power, ``Extends.bounded,
      ``GivesThrough.limit, ``GivesThrough.extend, ``FiniteTests.of_levels,
      ``FiniteTests.of_powers] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
