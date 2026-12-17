/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:16:25 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.InducedCharactersExist
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient
public import CatLib.Classification.RankThree.Moments.SignMoments
public import CatLib.FusionCategory.Sphericalization.Rules
public import CatLib.FusionCategory.Center.InducedUnitCharacters
public import CatLib.FusionCategory.Indicators.SecondIndicator
public import CatLib.Classification.RankFour.SecondMomentMeasure

/-! # The forced squared-twist sector in the spherical cover

The induced unit and its central sign translate contribute identical
weights. The transfer characters determine their weights in every rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour

open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter
open CatLib.SelfDualSphericalization CatLib.CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)
  [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- The squared-twist-one sector has normalized weight twice the inverse
square codegree sum of a complete family of cover characters. This applies
to every choice of complete family and so keeps prescribed field labels. -/
theorem forced_sector_of_characters {ι : Type*} [Fintype ι]
    (χ : ι → GrothendieckRing (Cover sd) →+* ℂ)
    (card : Fintype.card ι = Fintype.card (SimpleClass (Cover sd)))
    (distinct : ∀ i j, i ≠ j → ∃ l : SimpleClass (Cover sd),
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) :
    ∃ T : Finset (SimpleClass (Center (Cover sd))), T.card = 2*Fintype.card ι ∧
      (∀ b ∈ T, centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b = 1) ∧
      ∑ b ∈ T, centerWeight (coverPivotal sd) b = 2*∑ i, (codegree (χ i))⁻¹^2 := by
  let p := coverPivotal sd
  let D := ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep^2
  have dual (i) (j : SimpleClass (Cover sd)) :
      χ i (GrothendieckRing.of (j.repᘁ : Cover sd)) = χ i (GrothendieckRing.of j.rep) :=
    congrArg (χ i) (GrothendieckRing.of_iso (cover_selfDual sd j.rep).some.symm)
  have cg (i) := InducedUnit.codegree_positive (χ i) (dual i)
  have nz (i) : codegree (χ i) ≠ 0 := fun eq => by simpa [eq] using (cg i).1
  have sph := coverPivotal_spherical sd
  obtain ⟨b,dim⟩ := InducedUnit.constituents_of_characters p sph
    (SelfDualSphericalization.coverFusionMultiplicity_comm sd) χ card dual distinct nz
  have global : codegree (pivotalCharacter p) = D := by simp [D,codegree]
  have dp := InducedUnit.codegree_positive (pivotalCharacter p) (fun i => by
    simp only [pivotalCharacter_of]
    exact congrArg (TensorCategory.unitEndEquiv (C := Cover sd) (k := ℂ)).symm (sph i.rep).symm)
  rw [global] at dp
  have dn : D ≠ 0 := fun eq => by simpa [eq] using dp.1
  have pos (a : SimpleClass (Center (Cover sd))) (ha : a ∈ inducedUnitSupport) :
      0 < (pivotalDimension ℂ p a.rep.1).re := by
    obtain ⟨i,eq⟩ := b.surjective ⟨a,ha⟩
    have h := dim i
    rw [eq] at h
    change pivotalDimension ℂ p a.rep.1 = D / codegree (χ i) at h
    rw [h,← Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr dp.2),
      ← Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (cg i).2),← Complex.ofReal_div,
      Complex.ofReal_re]
    exact div_pos dp.1 (cg i).1
  obtain ⟨T,tc,tw,wt⟩ := RankThree.sign_forced_sector sd pos
  refine ⟨T,?_,tw,?_⟩
  · rw [tc]
    congr 1
    simpa using (Fintype.card_congr b).symm
  · rw [wt]
    congr 1
    rw [Finset.sum_subtype (inducedUnitSupport (C := Cover sd)) (fun _ => Iff.rfl),← b.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (pivotalDimension ℂ p (b i).1.rep.1/D)^2 = _
    rw [dim]
    change (D / codegree (χ i) / D)^2 = _
    field_simp [dn,nz i]

/-- Every self-dual category has such a complete family and a forced
sector, without splitting-field or multiplicity hypotheses. -/
theorem exists_forced_sector :
    ∃ (χ : SimpleClass (Cover sd) → GrothendieckRing (Cover sd) →+* ℂ)
      (T : Finset (SimpleClass (Center (Cover sd)))),
      T.card = 2*Fintype.card (SimpleClass (Cover sd)) ∧
      (∀ b ∈ T, centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b = 1) ∧
      ∑ b ∈ T, centerWeight (coverPivotal sd) b = 2*∑ i, (codegree (χ i))⁻¹^2 := by
  obtain ⟨χ,sep⟩ := InducedUnit.exists_full_character_family (coverPivotal sd)
    (SelfDualSphericalization.coverFusionMultiplicity_comm sd)
  exact ⟨χ,forced_sector_of_characters sd χ rfl sep⟩

variable [Fintype (SimpleClass C)]

/-- Lemma 3.2 before the final Cauchy inequality. Four times the inverse
square codegree sum of the cover is the combined mass of the ordinary
and signed rank-four rings. The comparison holds at each embedding. -/
theorem codegree_second_moment {ι : Type*} [Fintype ι] (σ : ℂ ≃ₐ[ℚ] ℂ)
    (χ : ι → GrothendieckRing (Cover sd) →+* ℂ)
    (card : Fintype.card ι = Fintype.card (SimpleClass (Cover sd)))
    (distinct : ∀ i j, i ≠ j → ∃ l : SimpleClass (Cover sd),
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) :
    (σ (signedSquaredDimension sd)).re * (4*(σ (∑ i, (codegree (χ i))⁻¹^2)).re-1) ≤
      ∑ i : SimpleClass C, ‖σ (positiveLiftDimension sd i)‖ := by
  obtain ⟨T,_,tw,wt⟩ := forced_sector_of_characters sd χ card distinct
  have bound := square_sector_bound (coverPivotal sd) (coverPivotal_spherical sd) σ T tw
  rw [wt,cover_dimension_eq_twice,← (simpleClasses sd).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_bool] at bound
  simp only [dimension_signed_simple,ite_true,Bool.false_eq_true,ite_false,map_neg,norm_neg,
    map_mul,map_ofNat,Complex.mul_re] at bound
  simp only [show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,zero_mul,sub_zero] at bound
  linarith only [bound]

omit [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
/-- The rank-four triangle and Cauchy inequalities for the three nonunit
signed dimensions give the square-root upper bound of Lemma 3.2. -/
theorem rank_four_signed_norm_sum (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∑ i : SimpleClass C, ‖σ (positiveLiftDimension sd i)‖) ≤
      1+Real.sqrt (3*((σ (signedSquaredDimension sd)).re-1)) := by
  let a (j : Fin 4) := ‖σ (positiveLiftDimension sd (e j))‖
  have dim (i : SimpleClass C) : pivotalDimension ℂ (coverPivotal sd) (positive sd i) =
      positiveLiftDimension sd i := coverPivotal_dimension sd _
  have one : a 0 = 1 := by
    have u : pivotalDimension ℂ (coverPivotal sd) (positive sd (fusionUnitClass ℂ)) = 1 :=
      (congrArg (TensorCategory.unitEndEquiv (C := Cover sd) (k := ℂ)).symm
        (pivotalDimension_iso _ (positiveUnitIso sd))).trans (pivotalDimension_unit _)
    simp [a,hu,← dim,u]
  have sq (j : Fin 4) : (σ (positiveLiftDimension sd (e j))^2).re = a j^2 := by
    have hr := sphericalDimension_galois_real (coverPivotal sd) (coverPivotal_spherical sd) σ (positive sd (e j))
    rw [dim] at hr
    have r := Complex.conj_eq_iff_re.mp hr
    dsimp only [a]
    conv_lhs => rw [← r,← Complex.ofReal_pow,Complex.ofReal_re]
    conv_rhs => rw [← r,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have eq : (σ (signedSquaredDimension sd)).re = ∑ j, a j^2 := by
    simp only [signedSquaredDimension,map_sum,Complex.re_sum,map_pow]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ => sq j
  rw [← e.sum_comp,eq]
  change (∑ j, a j) ≤ _
  simp only [Fin.sum_univ_four,one,one_pow]
  have lhs : 0 ≤ a 1+a 2+a 3 := by dsimp [a]; positivity
  have rad : 0 ≤ 3*(1+(a 1)^2+(a 2)^2+(a 3)^2-1) := by nlinarith only [sq_nonneg (a 1),sq_nonneg (a 2),sq_nonneg (a 3)]
  have bound : a 1+a 2+a 3 ≤ Real.sqrt (3*(1+(a 1)^2+(a 2)^2+(a 3)^2-1)) := by
    apply (sq_le_sq₀ lhs (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt rad]
    nlinarith only [sq_nonneg (a 1-a 2),sq_nonneg (a 1-a 3),sq_nonneg (a 2-a 3)]
  linarith only [bound]

end CatLib.RankFour
