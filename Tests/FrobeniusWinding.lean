/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:42:06 +08:00
-/
import CatLib.FusionCategory.Frobenius.TransversePaths
import CatLib.FusionCategory.Frobenius.RootDivisors
import Lean.Util.CollectAxioms

/-! Regression tests for the ramification criterion using transverse loops. -/

open CatLib.Frobenius.External.Companion.Specialization
open Mixed Mixed.Loops

open Lean in
run_cmd do
  for name in [``limits_closed, ``Loops.center, ``Centered.units,
      ``winding_divides, ``measured, ``Divisor.roots,
      ``Transverse.distinct, ``Fractions.generic, ``loop_of_endpoints,
      ``generic_exists, ``Sweep.valuation] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
