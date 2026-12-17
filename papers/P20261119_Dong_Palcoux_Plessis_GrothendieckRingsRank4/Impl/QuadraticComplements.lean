/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticSpectrumData
public import CatLib.Classification.RankFour.QuadraticGaloisPairing
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticSphericality
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticBounds

/-! # The remaining complementary pairs in the quadratic dimension branch

The two dimension orbits determine the norm ratio; the remaining two
ordinary and signed Casimir roots determine the complementary products.
For a nonspherical category, either the signed pair is short or the norms
agree and the ordinary pair is short. Neither polynomial can have root two.
-/
@[expose] public section
noncomputable section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization IntermediateField
open scoped IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In every true quadratic configuration a nonspherical category must
fall into a short complementary orbit, with no eigenvalue-two exceptions. -/
theorem quadratic_short_complements_of_nonspherical (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2) :
    ∃ S : QuadraticSpectrumData sd e,
      (S.g 2*S.g 3<100 ∨ S.g 0*S.g 1=S.f 0*S.f 1 ∧ S.f 2*S.f 3<100) ∧
      (∀ i,S.f i≠2) ∧ (∀ i,S.g i≠2) := by
  obtain ⟨S⟩ := exists_quadratic_spectrum sd e hu ns degree
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  have rank : Fintype.card (SimpleClass C)=4 := by simpa using (Fintype.card_congr e).symm
  have small : ¬fusionGlobalFPDim (C:=C) ℂ<1000 := fun cut => ns (spherical_of_globalFPDim_lt_1000 rank cut)
  refine ⟨S,?_,?_,?_⟩
  · by_contra! both
    apply small
    have cases : S.g 0*S.g 1≠S.f 0*S.f 1 ∨ 100≤S.f 2*S.f 3 := by tauto
    exact (Papers.RankFour.quadratic_census_of_common_field sd e hu S.σ ns K S.τ S.pair
      (perron_mem_signedDimensionField sd) S.signed_mem S.f S.g S.f_pos S.g_pos S.fp S.fp'
      S.dim S.dim' S.ordinary S.signed S.larger cases both.1).1
  · intro i hi
    apply ns (spherical_of_ordinary_codegree_two sd e hu ?_)
    rw [S.ordinary,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · intro i hi
    have deg : Module.finrank ℚ (signedDimensionField sd)=2 := by
      rwa [signedDimensionField_eq_perron_of_nonspherical sd rank ns]
    apply ns (spherical_of_quadratic_signed_codegree_two sd e hu deg ?_)
    rw [S.signed,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Section 3.2 of v2. The two complementary signed codegrees cannot both
be rational, including when the two characters have the same codegree. -/
theorem quadratic_signed_complements_not_both_rational (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2) (S : QuadraticSpectrumData sd e) :
    ¬((∃ q : ℚ,(q:ℝ)=S.g 2) ∧ (∃ q : ℚ,(q:ℝ)=S.g 3)) := by
  exact S.rational_complements_excluded sd e hu ns degree

end Papers.Rank4
