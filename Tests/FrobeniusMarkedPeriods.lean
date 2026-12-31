/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:15:07 +08:00
-/
import CatLib.FusionCategory.Frobenius.DiagonalPotentials
import Lean.Util.CollectAxioms

/-! Marked pentagon, detection, and diagonal disk inputs. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Association.View.period, ``Association.Compatible.congr, ``Association.all_markings,
      ``Association.slices, ``Association.five_cuts, ``Association.five_periods,
      ``Association.Compatible.detect, ``Association.disk_inputs, ``Association.disk_geometry] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
