/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:02:48 +08:00
-/
import CatLib.FusionCategory.Frobenius.ChannelWeights
import Lean.Util.CollectAxioms

/-! Regression tests for growth and specialization of recoupling matrices. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``slow_iff, ``small, ``term_mem,
      ``expand, ``slow_iterates, ``Reduces.sum,
      ``reduce_gauge, ``diagonal_blocks, ``forward_gauge,
      ``reverse_gauge, ``Matches.generate, ``Matches.no_decay,
      ``no_decay, ``BoundedWeights.slow, ``GaugeWeights.no_contraction] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
