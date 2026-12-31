/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:17:45 +08:00
-/
import CatLib.FusionCategory.Frobenius.OrderedIntervals
import Lean.Util.CollectAxioms

/-! Axiom checks for the interval coordinates. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Association.coherent, ``Association.Coherent.regroup, ``Association.Local.shift,
      ``Association.Coherent.edge, ``Association.Coherent.fixes_right, ``Association.Fixes.linear,
      ``Association.meridians, ``Association.ordered_period] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
