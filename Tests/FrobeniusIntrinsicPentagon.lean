/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:13:33 +08:00
-/
import CatLib.FusionCategory.Frobenius.FinitePentagon
import Lean.Util.CollectAxioms

/-! Eliminating the auxiliary four-point samples and bounding the word test. -/

open CatLib.Frobenius.Hodge.Weighted

open Lean in
run_cmd do
  for name in [``lift_core, ``Tests.intrinsic, ``Core.correct,
      ``Sample.corrected, ``intrinsic_iff, ``core_exists,
      ``core_iff_minimum, ``Words.full, ``core_iff_respects,
      ``basisTest_iff, ``boundary_bound, ``linear_iff,
      ``translate_iff, ``finite_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
