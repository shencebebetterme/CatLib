/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:18:45 +08:00
-/
import CatLib.FusionCategory.Frobenius.ReducedAction
import Lean.Util.CollectAxioms

/-! Regression tests for the deck group on a reduced configuration cover. -/

open CatLib.Frobenius.External.Companion.Specialization
open Mixed Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Gauss.perm, ``stable_extended, ``Gauss.algebraic,
      ``Gauss.embed, ``Gauss.agree, ``Gauss.match_lifts,
      ``Distinct.kill, ``algebraic_embedding, ``SpecialFiber.faithful,
      ``SpecialFiber.lift, ``SpecialFiber.action, ``SpecialFiber.onto,
      ``Refinement.FieldData.fixed_ordered, ``Refinement.FieldData.reduce] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
