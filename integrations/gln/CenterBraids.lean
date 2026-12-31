/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:05:00 +08:00
-/
import integrations.gln.ConfigurationIntegrality
import integrations.gln.WeightedPentagons
import CatLib.FusionCategory.Frobenius.ThreeStrandWeights
import Lean.Util.CollectAxioms

/-! # Three-strand semisimplicity and the reduction to two cohomological inputs

The marked tripod gives one weighted pentagon for the finitely many
recoupling blocks of a ribbon category. The ordinary CatLib argument
then splits their word algebras and the three-strand pure action.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External CategoryTheory FusionCenter Growth
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem mixed_braids {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) : Cable.MixedSplitting C :=
  Cable.mixed_splitting Tripod.weighted_pentagons r

theorem three_strands {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) : Disk.Slots.ThreeSplitting C :=
  Tripod.weighted_pentagons.three r

theorem block_traces {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) : Disk.Slots.BlockTraces C :=
  (Disk.Slots.three_iff_traces r).mp (three_strands r)

theorem remaining_center_braids : RemainingCenterBraids :=
  Tripod.weighted_pentagons.center

theorem theorem11_of_hodge_boundary
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  theorem11_of_remaining_geometry remaining_center_braids sec inj

open Palcoux in
theorem theorem11_intrinsic_of_hodge_boundary
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r)
    {C : Type*} [Category* C] [FusionCategory ℂ C] (X : C) [Simple X] :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C ^ 2 / squaredNorm ℂ X) ∧
    IsIntegral ℤ (TensorCategory.globalDim ℂ C / (positiveNorm X : ℂ)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (TensorCategory.globalDim ℂ C / pivotalDimension ℂ p X) :=
  theorem11_intrinsic_of_remaining_geometry remaining_center_braids sec inj X

open Lean in
run_cmd do
  for name in [``mixed_braids, ``three_strands, ``block_traces,
      ``remaining_center_braids, ``theorem11_of_hodge_boundary, ``theorem11_intrinsic_of_hodge_boundary] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
