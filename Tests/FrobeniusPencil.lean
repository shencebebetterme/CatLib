/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:30:53 +08:00
-/
import CatLib.FusionCategory.Frobenius.PencilFibres
import CatLib.FusionCategory.Frobenius.CollisionLocus
import CatLib.FusionCategory.Frobenius.SmallPolynomialFibres
import Lean.Util.CollectAxioms

/-! Axiom checks for the rational pencil and its branched cover. -/

open CatLib.Frobenius.Pencil

open Lean in
run_cmd do
  for name in [``distinct, ``discr_dense, ``far_outside,
      ``postcompose, ``Cover.regular, ``Cover.image,
      ``Cover.cuts, ``Cover.basepoint, ``small] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
