/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:06:12 +08:00
-/
import CatLib.FusionCategory.Frobenius.MixedPurity
import Lean.Util.CollectAxioms

/-! Regression tests for purity over valuation rings. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed

open Lean in
run_cmd do
  for name in [``Infinitesimal.restrict_etale, ``Infinitesimal.taylor, ``Infinitesimal.Taylor.equivariant,
      ``Tests.intersection, ``Tests.normalize, ``Tests.regular,
      ``Tests.clear, ``Tests.difference, ``Infinitesimal.translations,
      ``Tests.free, ``Tests.etale] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
