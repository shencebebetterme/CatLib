/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:57:27 +08:00
-/
import CatLib.FusionCategory.Frobenius.FiberBounds
import CatLib.FusionCategory.Frobenius.RelativeSection
import CatLib.FusionCategory.Frobenius.InvariantDetection
import CatLib.FusionCategory.Frobenius.UnramifiedQuotient
import Lean.Util.CollectAxioms

/-! Generic fiber reduction for the comparison of strict weight bounds. -/

open CatLib.Frobenius.External.Companion

open Lean in
run_cmd do
  for name in [``FrobeniusMap.below_of_relations, ``FrobeniusMap.below_of_image, ``matching_inverse,
      ``StrictBound.split, ``FiberSequence.retraction, ``FiberSequence.bound_step,
      ``RelativeGroup.generates, ``RelativeGroup.factor, ``RelativeGroup.projections,
      ``RelativeGroup.factor_fiber, ``RelativeGroup.factor_geom,
      ``RelativeGroup.splits_of_trivial, ``RelativeGroup.splits_of_decomposition,
      ``NormalInclusion.unramified_universal, ``NormalInclusion.degree_test,
      ``NormalInclusion.invariant_mod] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
