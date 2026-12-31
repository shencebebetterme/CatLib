/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:49:16 +08:00
-/
import CatLib.FusionCategory.Frobenius.VerticalRefinement
import Lean.Util.CollectAxioms

/-! Regression tests for good reduction at the generic point of a configuration chart. -/

open CatLib.Frobenius.External.Companion.Specialization
open Mixed Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``ManyUnits.full, ``Scales.strict, ``finite_trivial,
      ``Distinct.free, ``gauss_exists, ``Gauss.scales,
      ``Gauss.fraction, ``Over.parameters, ``Refinement.field_exists,
      ``Refinement.FieldData.galois, ``Refinement.FieldData.layer_bounded, ``Refinement.FieldData.vertical_free] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
