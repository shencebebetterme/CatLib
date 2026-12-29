/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:50:33 +08:00
-/
module

public import CatLib.Classification.RankTwo.SphericalCover.SphericalCoverDimensionsDescent
public import CatLib.Classification.RankThree.Classification
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Classification.RankFive.Sphericality

/-! # Sphericality of complex fusion categories through rank five -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Every complex fusion category of rank at most five is sphericalizable. -/
theorem spherical_of_rank_le_five (h : Nat.card (SimpleClass C) ≤ 5) :
    AdmitsSphericalStructure C := by
  by_cases five : Nat.card (SimpleClass C) = 5
  · exact RankFive.spherical_of_rank_five five
  by_cases four : Nat.card (SimpleClass C) = 4
  · exact RankFour.spherical_of_rank_four four
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card] at h four five
  by_cases three : Fintype.card (SimpleClass C) = 3
  · exact RankThree.category_admits_spherical three
  by_cases two : Fintype.card (SimpleClass C) = 2
  · exact RankTwo.SphericalCover.rankTwo_admits_spherical two
  let := Fintype.card_le_one_iff_subsingleton.mp
    (show Fintype.card (SimpleClass C) ≤ 1 by omega)
  let : Unique (SimpleClass C) := ⟨⟨fusionUnitClass ℂ⟩,fun i => Subsingleton.elim _ _⟩
  apply BalancedCover.spherical_of_weaklyIntegral C
  refine ⟨1,?_⟩
  rw [fusionGlobalFPDim_eq_sum,Fintype.sum_unique]
  change fusionFPDim ℂ (fusionUnitClass (C := C) ℂ).rep ^ 2 = _
  rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  norm_num

end CatLib
