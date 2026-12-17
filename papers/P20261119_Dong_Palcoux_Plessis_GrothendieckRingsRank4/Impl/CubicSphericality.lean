/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicGaloisPairing
public import CatLib.Classification.RankFour.DualPairSpherical

/-! # Sphericality in the cubic dimension-field branch -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open scoped IntermediateField

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every rank-four complex fusion category whose global Frobenius–Perron
dimension generates a cubic field admits a spherical structure. The cubic
trace obstruction of v2, §3.2, applies in every dimension. -/
theorem spherical_of_cubic (rank : Fintype.card (SimpleClass C)=4)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) :
    AdmitsSphericalStructure C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_contra ns
    obtain ⟨e,hu,_⟩ := category_number_duality ℂ rank
    exact cubic_pairing_excludes sd e hu ns degree
  · exact spherical_of_not_selfDualSimples rank sd

end Papers.Rank4
