/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CubicSphericality
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticDescent
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuarticDescent
public import CatLib.Classification.RankFour.DimensionFieldDegrees

/-! # Sphericality of rank-four complex fusion categories -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- Every complex fusion category of rank four admits a spherical structure
(the sphericality assertion of Theorem 3.1 in v2, Theorem 12.3 in v1).
In the self-dual case a counterexample would have a quadratic, cubic, or
quartic Perron field. -/
theorem spherical_of_rank_four {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C)=4) :
    AdmitsSphericalStructure C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_contra ns
    rcases (dimensionField_degrees sd rank ns).1 with two | three | four
    · exact ns (spherical_of_quadratic_perron rank two)
    · exact ns (spherical_of_cubic rank three)
    · exact ns (spherical_of_quartic rank four)
  · exact spherical_of_not_selfDualSimples rank sd

end Papers.Rank4
