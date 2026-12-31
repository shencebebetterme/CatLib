/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:31:13 +08:00
-/
import CatLib.FusionCategory.Frobenius.TamePieces
import Lean.Util.CollectAxioms

/-! Regression tests for root charts in mixed characteristic. -/

open CatLib.Frobenius.External.Companion.Specialization
open Mixed Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Above.gauss_iff, ``Gauss.roots, ``Spanning.gauss,
      ``piece_params, ``piece_gauss, ``piece_open,
      ``Refinement.FieldData.open_distinct, ``root_tests, ``tame_pieces] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
