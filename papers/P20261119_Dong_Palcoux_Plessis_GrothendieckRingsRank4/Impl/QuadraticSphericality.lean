/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticCodegreeTwo
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.BoundedSphericality

/-! # Sphericality at codegree two

Theorem 7.2 follows from the quadratic dimension cutoff and the bounded
census. The ordinary Casimir root two also gives sphericality independently
of the degree of the dimension field.
-/
@[expose] public section
noncomputable section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Theorem 7.2. A quadratic signed dimension field and a signed formal
codegree two force a spherical structure on the original category. -/
theorem spherical_of_quadratic_signed_codegree_two (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (quadratic : Module.finrank ℚ (signedDimensionField sd)=2)
    (two : (tensorCasimirPolynomial (signedTensor sd e)).eval 2=0) : AdmitsSphericalStructure C := by
  by_contra ns
  exact ns (spherical_of_globalFPDim_lt_1000 (by simpa using (Fintype.card_congr e).symm)
    (signed_casimir_two_cutoff sd e hu ns quadratic two))

/-- A formal codegree two in the ordinary fusion ring forces sphericality
for any self-dual rank-four complex fusion category. -/
theorem spherical_of_ordinary_codegree_two (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (two : (tensorCasimirPolynomial (ordinaryTensor e)).eval 2=0) : AdmitsSphericalStructure C := by
  by_contra ns
  exact ns (spherical_of_globalFPDim_lt_1000 (by simpa using (Fintype.card_congr e).symm)
    (ordinary_casimir_two_cutoff sd e hu ns two))

end Papers.Rank4
