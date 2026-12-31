/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:29:13 +08:00
-/
import CatLib.FusionCategory.Frobenius.AbelianMonodromy
import Lean.Util.CollectAxioms

/-! Boundary detection with arbitrary virtually abelian monodromy. -/

open CatLib.Frobenius.Growth.Torus

open Lean in
run_cmd do
  for name in [``finite_roots, ``finite_diagonal, ``finite_lift,
      ``Varies.equal, ``action_of_samples, ``interpolate,
      ``VariesAction.torsion, ``Diagonal.character, ``Diagonal.family,
      ``Diagonal.fan, ``extends_axis, ``diagonal_neighborhood,
      ``eigenbasis, ``VirtuallyAbelian.basis, ``VirtuallyAbelian.realize,
      ``VirtuallyAbelian.fan, ``VirtuallyAbelian.boundary] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
