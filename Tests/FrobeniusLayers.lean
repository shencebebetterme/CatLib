/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:19:56 +08:00
-/
import CatLib.FusionCategory.Frobenius.FiniteConfiguration
import CatLib.FusionCategory.Frobenius.MonodromyBraids
import Lean.Util.CollectAxioms

/-! Regression tests for the finite configuration layers and their braid quotients. -/

open CatLib.Frobenius.External.Companion.Specialization
open CatLib.Frobenius.External.Companion.Specialization.Arrangement

open Lean in
run_cmd do
  for name in [``Diagonal.Bounds.surjective, ``Diagonal.Bounds.rotate, ``Diagonal.based_disk,
      ``Diagonal.connecting, ``Diagonal.based_turn, ``Diagonal.Bounds.braid,
      ``Images.power_surjection, ``Detectors.Bounded.detects, ``Detectors.bounded,
      ``Detectors.realize, ``Detectors.Frame.independent, ``Detectors.Frame.deck_onto,
      ``Detectors.Frame.galois, ``Detectors.Frame.fixed_in, ``Detectors.Frame.unram,
      ``Detectors.Frame.present, ``Detectors.Frame.Presentation.invariant, ``Detectors.Frame.Presentation.layer] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
