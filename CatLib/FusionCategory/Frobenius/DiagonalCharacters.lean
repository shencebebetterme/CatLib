/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:38:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalDisk
public import CatLib.FusionCategory.Frobenius.Proposition41

/-! # Reduction to the diagonal colors of the disk coinvariant algebra -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory Limits DeligneTensorProduct ColoredBraid FullFiber
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- High-content pure traces for the words in the diagonal labels
of the product with the reverse braiding. -/
def DiagonalCharacters : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      HighPureCharacters (color ℂ (ofFusion ℂ M M))

theorem diagonalCharacters_iff : DiagonalCharacters ↔ Proposition41 := by
  constructor
  · intro h M _ _ _ r hr
    let := SimpleClass.fintype ℂ M
    let : BraidedFusionCategory ℂ M := @BraidedFusionCategory.ofExisting ℂ _ M _ _ _
    exact (diagonal_spectrum_iff M r).mp (h M r hr)
  · intro h M _ _ _ r hr
    exact (diagonal_spectrum_iff M r).mpr (h M r hr)

theorem central_bounds_of_diagonalCharacters (h : DiagonalCharacters) : AllCentralBounds :=
  central_bounds_of_proposition41 (diagonalCharacters_iff.mp h)

end CatLib.Frobenius.Palcoux
