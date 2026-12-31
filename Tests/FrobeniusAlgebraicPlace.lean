/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:15:32 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedConstantField
import Lean.Util.CollectAxioms

/-! The residue field, norm, arithmetic Frobenius and positive powers. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``AtCusp.pow, ``prime_algebraic, ``residue_equiv,
      ``LocalPlace.cofinal, ``LocalPlace.char, ``LocalPlace.frobenius,
      ``Rational.special_residue, ``Rational.restrict_pow] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
