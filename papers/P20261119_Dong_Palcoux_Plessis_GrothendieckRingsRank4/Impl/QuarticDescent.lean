/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuarticSphericality
public import CatLib.Classification.RankFour.QuarticPeriodicMoments

/-! # Sphericality in the quartic dimension-field branch -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open scoped IntermediateField

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Theorem 9.1. In the nonspherical, self-dual branch a quartic Perron
field forces global Frobenius–Perron dimension below 950. -/
theorem quartic_dimension_cutoff (rank : Fintype.card (SimpleClass C)=4)
    (sd : SelfDualSimples C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯=4)
    (ns : ¬AdmitsSphericalStructure C) : fusionGlobalFPDim (C := C) ℂ < 950 := by
  obtain ⟨e,hu,_⟩ := category_number_duality ℂ rank
  exact quartic_dimension_lt_of_moments sd e hu degree ns QuarticBounds.Outside.checkedThrough41
    (quartic_short_moment_budget sd e degree ns) (quartic_periodic_moment_budget sd e degree ns)

/-- Every rank-four complex fusion category whose global Frobenius–Perron
dimension generates a quartic field admits a spherical structure. -/
theorem spherical_of_quartic (rank : Fintype.card (SimpleClass C)=4)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯=4) :
    AdmitsSphericalStructure C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_contra ns
    have bound := quartic_dimension_cutoff rank sd degree ns
    exact ns (spherical_of_globalFPDim_lt_1000 rank (bound.trans (by norm_num)))
  · exact spherical_of_not_selfDualSimples rank sd

end Papers.Rank4
