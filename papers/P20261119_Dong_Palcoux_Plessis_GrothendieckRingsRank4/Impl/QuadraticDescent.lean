/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticShortOrdinary
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticShortSigned

/-! # Sphericality in the quadratic dimension branch of rank four

The long-pair comparison and the two short-pair exclusions exhaust the
ordinary and signed complementary spectra. The bounded census concludes
the proof for the original category.
-/
@[expose] public section
noncomputable section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization IntermediateField
open scoped IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every complex rank-four fusion category whose global Frobenius–Perron
dimension has degree two admits a spherical structure. -/
theorem spherical_of_quadratic_perron (rank : Fintype.card (SimpleClass C)=4)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2) : AdmitsSphericalStructure C := by
  by_contra ns
  have sd : SelfDualSimples C := by
    by_contra bad
    exact ns (spherical_of_not_selfDualSimples rank bad)
  obtain ⟨e,hu,_⟩ := category_number_duality ℂ rank
  obtain ⟨S,cases,_,_⟩ := quadratic_short_complements_of_nonspherical sd e hu ns degree
  apply ns (spherical_of_globalFPDim_lt_1000 rank ?_)
  by_cases signed : S.g 2*S.g 3<100
  · exact quadratic_signed_short_cutoff sd e hu ns degree S signed
  · obtain ⟨same,ordinary⟩ := cases.resolve_left signed
    exact quadratic_ordinary_short_cutoff sd e hu ns degree S same ordinary (le_of_not_gt signed)

end Papers.Rank4
