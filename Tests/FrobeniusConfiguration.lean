/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:33:00 +08:00
-/
import CatLib.FusionCategory.Frobenius.ColoredConfiguration
import Lean.Util.CollectAxioms

/-! Checks for the configuration-space comparison in §4. -/

open CatLib CatLib.PlaneConfiguration CatLib.Frobenius.ColoredBraid

variable {I : Type 1} {n : ℕ} (w : Fin n → I)

example : IsEilenbergMacLaneOne (stabilizer w) (Configuration w) :=
  configuration_classifies w

noncomputable example : FundamentalGroup (Configuration w) (basePoint w) ≃* stabilizer w :=
  monodromyBraids w

example (a : (configurationGroup w)ᵐᵒᵖ) :
    artinLoops n (configurationBraids w a).val = Intermediate.forgetLoop (colorPerm w) a :=
  forget_configuration w a

open Lean in
run_cmd do
  for name in [``configuration_classifies, ``monodromyBraids, ``forget_configuration,
      ``Intermediate.covering_mark, ``Intermediate.covering_erase] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
