/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:00:30 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedSpecialization
import Lean.Util.CollectAxioms

/-! Frobenius comparison on one common geometric quotient. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``Semi.coset, ``Semi.continuous, ``Semi.outside_act,
      ``Slice.restrict_conj, ``compact_lifts, ``Slice.frobenius,
      ``Comparison.paired_act, ``Comparison.paired_ratio, ``Comparison.simultaneous,
      ``Tower.realization] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
