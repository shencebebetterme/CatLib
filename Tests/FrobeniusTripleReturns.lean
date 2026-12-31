/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:08:46 +08:00
-/
import CatLib.FusionCategory.Frobenius.TripleReturns
import Lean.Util.CollectAxioms

/-! Mixed-label tests on two twist eigenspaces. -/

open CatLib.Frobenius.ShortSpan CatLib.Frobenius.Disk.Slots

open Lean in
run_cmd do
  for name in [``obstruction, ``NullSpace.conjugate, ``NullSpace.sandwich,
      ``NullSpace.eigen, ``NullSpace.trace_zero, ``sandwich_vanish,
      ``spread_step, ``stable_of_generators, ``spread_le,
      ``short_middle, ``separates_iff_returns, ``block_iff_pair,
      ``remaining_iff_pair, ``three_iff_pair] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
