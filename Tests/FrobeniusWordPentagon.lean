/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:49:37 +08:00
-/
import CatLib.FusionCategory.Frobenius.CoherentWord
import Lean.Util.CollectAxioms

/-! Regression tests for the five evaluations of the arithmetic word. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Cable

open Lean in
run_cmd do
  for name in [``system_exists, ``System.natural, ``System.assoc_natural,
      ``System.assoc_unit, ``Four.ab, ``Four.bc,
      ``Four.ac, ``Four.simultaneous, ``Four.Lift.one,
      ``Four.Lift.two, ``Four.Lift.three, ``Four.Lift.four,
      ``Four.Lift.five, ``Four.repeated, ``Pentagon.retract,
      ``simple_pentagon] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
