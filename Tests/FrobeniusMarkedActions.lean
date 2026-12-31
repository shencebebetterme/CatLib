/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:09:40 +08:00
-/
import CatLib.FusionCategory.Frobenius.CenteredAction
import Lean.Util.CollectAxioms

/-! Geometric groups in arbitrary characteristic and centering by the inertia normalizer. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``Rational.tr, ``Rational.algebraic, ``Rational.closed,
      ``Rational.galois, ``Rational.includeGeo_continuous, ``Rational.image,
      ``Rational.closed_embedding, ``Rational.rational_over, ``Semi.center] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
