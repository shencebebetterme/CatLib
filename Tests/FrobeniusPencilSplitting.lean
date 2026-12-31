/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:53:10 +08:00
-/
import CatLib.FusionCategory.Frobenius.SplittingByPencils
import Lean.Util.CollectAxioms

/-! Axiom checks for the regular representation argument. -/

open CatLib.Frobenius.Pencil

open Lean in
run_cmd do
  for name in [``Periodic.det, ``Transport.iterate, ``Transport.inner,
      ``Transport.regular, ``regular_implies_splitting, ``suitable,
      ``Transport.splitting] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
