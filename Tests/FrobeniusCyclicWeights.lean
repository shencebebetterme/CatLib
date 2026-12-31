/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:15:25 +08:00
-/
import CatLib.FusionCategory.Frobenius.CyclicWeights
import Lean.Util.CollectAxioms

/-! Regression tests for the weight argument for cyclic systems. -/

open CatLib.Frobenius.External.Companion

open Lean in
run_cmd do
  for name in [``Weights.quotient_root, ``Weights.hom_upper, ``Weights.hom_below,
      ``Weights.continuous_hom, ``Weights.invariant, ``Weights.Vanish.primitive,
      ``Weights.Vanish.simultaneous, ``Weights.off_mul, ``Weights.off_continuous,
      ``Weights.corrected_commute, ``Weights.quotient_cyclic, ``Weights.cyclic_excludes,
      ``Weights.merge, ``Weights.atom, ``Weights.simple_restriction,
      ``Weights.SameSign.pure, ``Weights.cyclic_lower, ``Weights.geometric_splitting,
      ``Weights.cyclic_splitting] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
