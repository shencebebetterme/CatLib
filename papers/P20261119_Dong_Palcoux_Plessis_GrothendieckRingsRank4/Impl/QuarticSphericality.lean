/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.TheoreticalBounds
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.BoundedSphericality
public import CatLib.Classification.RankFour.QuarticExceptional
public import CatLib.Classification.RankFour.QuarticShortMoments

/-! # Sphericality in the quartic branch omitting √2 -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open scoped IntermediateField

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The nonexceptional quartic estimate and the signed census prove
sphericality for every self-dual rank-four category in this field branch. -/
theorem spherical_of_quartic_no_sqrt_two (rank : Fintype.card (SimpleClass C)=4)
    (sd : SelfDualSimples C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯=4)
    (out : (Real.sqrt 2:ℂ) ∉ signedDimensionField sd) : AdmitsSphericalStructure C := by
  by_contra ns
  obtain ⟨bound,_⟩ := Papers.RankFour.quartic_census_of_no_sqrt_two rank sd degree ns out
  exact ns (spherical_of_globalFPDim_lt_1000 rank (bound.trans (by norm_num)))

/-- Every degree-four self-dual rank-four category outside the single
field ℚ(√2,√5) admits a spherical structure. -/
theorem spherical_of_quartic_nonexceptional (rank : Fintype.card (SimpleClass C)=4)
    (sd : SelfDualSimples C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯=4)
    (out : signedDimensionField sd≠IntermediateField.adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)}) :
    AdmitsSphericalStructure C := by
  by_contra ns
  obtain ⟨e,hu,_⟩ := category_number_duality ℂ rank
  have bound := quartic_dimension_lt_of_moments sd e hu degree ns QuarticBounds.Outside.checkedThrough41
    (quartic_short_moment_budget sd e degree ns) (fun eq => False.elim (out eq))
  exact ns (spherical_of_globalFPDim_lt_1000 rank (bound.trans (by norm_num)))

end Papers.Rank4
