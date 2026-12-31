/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:56:08 +08:00
-/
import CatLib.FusionCategory.Frobenius.SpectralPrimitives
import Lean.Util.CollectAxioms

/-! Choosing four-point representatives by spectral separation. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Spectrum.separate, ``Spectrum.change_outside, ``Coordinates.core,
      ``Coordinates.Test.finite_list, ``Coordinates.universal] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
