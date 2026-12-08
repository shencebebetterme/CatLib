module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticPositiveMeasure

/-! # The order-eight Fejér estimate for the unsquared quartic twist measure -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- For a mass-four measure with the first seven alternating moments, the
atom at one is at most 9/8. The degree-seven Fejér polynomial vanishes at
minus one and is nonnegative throughout the unit circle. -/
theorem unsquared_fejer_seven {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (pos : ∀ i, 0 ≤ w i) (unit : ∀ i, ‖z i‖ = 1) (mass : ∑ i, w i = 4)
    (moments : ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
      ∑ i, w i * ((z i)^n).re = if Even n then 1 else 1/2) :
    (∑ i, if z i = 1 then w i else 0) ≤ 9/8 := by
  let x (i : ι) := (z i).re
  let F (a : ℝ) := 4*(1+a)*a^2*(2*a^2-1)^2
  have bound : 8*(∑ i, if z i=1 then w i else 0) ≤ ∑ i, w i*F (x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases eq : z i=1
    · norm_num [eq,x,F,mul_comm]
    · rw [ite_eq_right eq,mul_zero]
      have lo := (abs_le.mp (Complex.abs_re_le_norm (z i))).1
      rw [unit] at lo
      exact mul_nonneg (pos i) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (by dsimp [x]; linarith)) (sq_nonneg _)) (sq_nonneg _))
  have moment (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 7) :
      ∑ i, w i * RankThree.cosinePower n (x i) = if Even n then 1 else 1/2 := by
    simpa only [x,fun i => RankThree.cosinePower_re (z i) (by rw [Complex.normSq_eq_norm_sq,unit,one_pow]) n] using moments n lo hi
  have total : ∑ i, w i*F (x i) = 9 := by
    let t (n : ℕ) (i : ι) := w i * RankThree.cosinePower n (x i)
    calc
      _ = ∑ i, (w i + (7/4)*t 1 i + (3/2)*t 2 i + (5/4)*t 3 i + t 4 i +
          (3/4)*t 5 i + (1/2)*t 6 i + (1/4)*t 7 i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [F,t,RankThree.cosinePower]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,←Finset.mul_sum,mass,t,
          moment 1 (by decide) (by decide),moment 2 (by decide) (by decide),
          moment 3 (by decide) (by decide),moment 4 (by decide) (by decide),
          moment 5 (by decide) (by decide),moment 6 (by decide) (by decide),
          moment 7 (by decide) (by decide)]
        norm_num
  linarith

open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The short unsquared moment bound of §3 for an actual nonspherical cover
whose quartic signed dimension field does not contain the square root of five. -/
theorem quartic_short_moment_budget (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (degree : Module.finrank ℚ (IntermediateField.adjoin ℚ {(fusionGlobalFPDim (C := C) ℂ : ℂ)})=4)
    (ns : ¬AdmitsSphericalStructure C) (outside : (Real.sqrt 5 : ℂ) ∉ signedDimensionField sd) :
    2*(reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re +
      (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re ≤ 9/8 := by
  classical
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  obtain ⟨m,w,z,pos,unit,mass,plus,_,mom⟩ := quartic_positive_twist_measure sd e degree ns
  have rank : Fintype.card (SimpleClass C)=4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  let K := signedDimensionField sd
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  have four : Module.finrank ℚ K=4 := by
    rw [show K = _ from signedDimensionField_eq_perron sd (degree.trans rank.symm),degree]
  have real : ∀ x ∈ K, star x=x := by
    have ext : (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp K.val=K.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ ⟨i,rfl⟩
      change star (positiveLiftDimension sd i) = positiveLiftDimension sd i
      have eq : pivotalDimension ℂ (coverPivotal sd) (positive sd i) = positiveLiftDimension sd i := coverPivotal_dimension sd _
      rw [←eq]
      exact sphericalDimension_real _ (coverPivotal_spherical sd) _
    exact fun x hx => DFunLike.congr_fun ext ⟨x,hx⟩
  apply plus.trans (unsquared_fejer_seven w z pos ?_ mass ?_)
  · intro i
    obtain ⟨k,hk,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (unit i)
    exact Complex.norm_eq_one_of_pow_eq_one h hk.ne'
  · exact fun n lo hi => mom n lo (quartic_short_intersections K four real outside n lo hi)

end CatLib.RankFour
