/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:21:34 +08:00
-/
import CatLib.FusionCategory.Frobenius.ArithmeticMarkedLine
import Lean.Util.CollectAxioms

/-! The cyclic arithmetic extension and its two marked Frobenius lifts. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``Rational.degree, ``Rational.lifted, ``CatLib.Frobenius.External.Companion.Weights.cyclic_operator,
      ``CatLib.Frobenius.External.Companion.Weights.extend_closed, ``Realization.arithmetic] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
