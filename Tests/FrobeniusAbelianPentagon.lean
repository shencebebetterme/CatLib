/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:43:23 +08:00
-/
import CatLib.FusionCategory.Frobenius.AbelianPentagon
import Lean.Util.CollectAxioms

/-! Axiom audit for the virtually abelian pentagon tests. -/

open CatLib.Frobenius.Growth.Torus

open Lean in
run_cmd do
  for name in [``Correction.residual, ``Correction.apply, ``Correction.system,
      ``Correction.exact, ``Correction.preserve, ``FaceConditions.adjust,
      ``FaceConditions.at_place, ``at_place_iff, ``Varies.hom,
      ``rank_test, ``membership, ``defects_iff,
      ``feasible_iff, ``feasible_transfer, ``Table.iff_conditions,
      ``Table.feasible, ``Table.transfer, ``Table.torsion,
      ``Diagonal.virtual, ``abelian_ss, ``VirtuallyAbelian.restriction,
      ``VirtuallyAbelian.bundled, ``aligned_expansion, ``Diagonal.five,
      ``VirtuallyAbelian.five, ``VirtuallyAbelian.sample, ``VirtuallyAbelian.samples,
      ``VirtuallyAbelian.pentagon] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
