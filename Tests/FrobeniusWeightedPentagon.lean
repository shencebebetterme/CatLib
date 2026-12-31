/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:58:51 +08:00
-/
import CatLib.FusionCategory.Frobenius.WeightedPentagon
import Lean.Util.CollectAxioms

/-! Common scalar weights and twisted group cohomology on the five-point chamber. -/

open CatLib.Frobenius.Hodge.Weighted

open Lean in
run_cmd do
  for name in [``finite_weights, ``simultaneous_mod, ``System.forms,
      ``period, ``Sample.solves_iff, ``Sample.inSpan_iff,
      ``Tests.common, ``Tests.pentagon, ``fixed_zero,
      ``Selected.gap, ``Family.realize, ``Sample.inSpan,
      ``pentagon_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
