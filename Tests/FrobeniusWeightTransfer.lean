/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:37:26 +08:00
-/
import CatLib.FusionCategory.Frobenius.WeightTransfer
import Lean.Util.CollectAxioms

/-! Weight normalization and transfer across a single rotation. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Spectrum.natural, ``Spectrum.multiply, ``Spectrum.pure_det,
      ``Spectrum.radial_unit, ``Spectrum.normalize, ``Spectrum.balanced,
      ``Spectrum.equal_of_balanced, ``Spectrum.transfer] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
