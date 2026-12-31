/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:28:22 +08:00
-/
import CatLib.FusionCategory.Frobenius.OrderedDiscreteness
import Lean.Util.CollectAxioms

/-! Arithmetic transport and discreteness for full faces. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association
open CatLib.Frobenius.AlgebraicPoints

open Lean in
run_cmd do
  for name in [``evaluate_mem, ``split_mem, ``split_sibling,
      ``Coherent.suffix, ``Coherent.surround, ``Coherent.cut_frame,
      ``face_bounds, ``branch_le_iff, ``Testing.transport_faces,
      ``Carries.comp, ``Testing.carries, ``Carries.pull,
      ``Undetected.no_fan, ``Carries.transfer, ``Testing.translate_failure,
      ``Testing.variations, ``eval_ground, ``avoid,
      ``Operators.fixed, ``op_mul, ``op_unit,
      ``NumberAction.fixed, ``keep_conjugacy, ``NumberFailure.failed,
      ``NumberFailure.linear, ``specialized_undetected, ``avoid_trace,
      ``keep_intervals, ``number_variations, ``WeightedFaces.orbit,
      ``WeightedFaces.traces, ``WeightedFaces.number_traces, ``WeightedFaces.finite_iff,
      ``ordered_unique, ``ordered_discrete_iff, ``remaining_discrete_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
