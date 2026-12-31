/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:10:39 +08:00
-/
import CatLib.FusionCategory.Frobenius.SimultaneousPotentials
import Lean.Util.CollectAxioms

/-! From pure frames to one choice of ordered potentials. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Association.Coherent.walk, ``Association.discrete_pair, ``Association.Reach.pure,
      ``Association.View.reverse, ``Association.View.zero, ``Association.from_data,
      ``Association.Testing.potential, ``Association.simultaneous] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
