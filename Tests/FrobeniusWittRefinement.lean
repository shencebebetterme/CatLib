/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:36:30 +08:00
-/
import CatLib.FusionCategory.Frobenius.WittRefinement
import Lean.Util.CollectAxioms

/-! Regression tests for descent through covers of relative degree prime to p. -/

open CatLib.Frobenius.External.Companion.Specialization
open Mixed Arrangement.Diagonal Detectors

open Lean in
run_cmd do
  for name in [``Subcover.galois, ``Subcover.ker, ``Subcover.distinct,
      ``Subcover.inert, ``separated_gauss, ``differences_at,
      ``translation_free, ``Refinement.viewed_circle, ``Refinement.FieldData.sum_sweep,
      ``Loops.Transverse.subcover, ``Refinement.FieldData.transverse_sum, ``Refinement.FieldData.interior,
      ``Frame.reduced_bounded, ``Bounded.factor, ``Refinement.FieldData.finite_image,
      ``realize_refinement, ``extends_record, ``Images.power_covers] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
