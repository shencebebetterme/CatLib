/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:27:15 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticIndicatorMoments
public import CatLib.Classification.RankFour.Moments
public import CatLib.Classification.RankFour.CasimirMomentBridge

/-! # The squared-twist atom bound for an actual quartic spherical cover -/

@[expose] public section
noncomputable section

namespace CatLib.RankFour

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
open SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
  [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

private theorem averaged_sector (rank : Fintype.card (SimpleClass C) = 4)
    (T : Finset (SimpleClass (Center (Cover sd)))) (q : ℚ)
    (support : ∀ b ∈ T, centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b = 1)
    (weight : ∑ b ∈ T, centerWeight (coverPivotal sd) b = (q : ℂ))
    (m : ℕ) (τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ))
    (mom : ∀ r : ℕ, 1 ≤ r → r ≤ m → (∑ i, τ i (∑ b, centerWeight (coverPivotal sd) b *
      centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b ^ r)).re = 1) :
    ∃ W X : SimpleClass C × SimpleClass (Center (Cover sd)) → ℝ,
      (∀ x, 0 ≤ W x) ∧ (∀ x, -1 ≤ X x) ∧ (∑ x, W x = 4) ∧
      (∀ r, 1 ≤ r → r ≤ m → ∑ x, W x * RankThree.cosinePower r (X x) = 1) ∧
      4*(q : ℝ) ≤ ∑ x, if X x = 1 then W x else 0 := by
  classical
  let w := centerWeight (coverPivotal sd)
  let θ := centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd)
  obtain ⟨total,pos,torsion⟩ := centerMeasure_properties (coverPivotal sd) (coverPivotal_spherical sd)
  let W (x : SimpleClass C × SimpleClass (Center (Cover sd))) := (τ x.1 (w x.2)).re
  let X (x : SimpleClass C × SimpleClass (Center (Cover sd))) := (τ x.1 (θ x.2)).re
  have norm (i b) : ‖τ i (θ b)‖ = 1 := by
    obtain ⟨m,hm,he⟩ := torsion b
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, show θ b ^ m = 1 from he,map_one]) hm.ne'
  have lower (x) : -1 ≤ X x := by
    simpa only [X,norm] using (abs_le.mp (Complex.abs_re_le_norm (τ x.1 (θ x.2)))).1
  have zero (x) : 0 ≤ W x := (pos _ _).1
  have totalW : ∑ x, W x = 4 := by
    simp [W,w,Fintype.sum_prod_type,← Complex.re_sum,← map_sum,total,rank]
  have power (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ m) :
      ∑ x, W x * RankThree.cosinePower r (X x) = 1 := by
    rw [← mom r lo hi]
    simp only [Fintype.sum_prod_type,W,X,w,θ,map_sum,map_mul,map_pow,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro b _
    rw [RankThree.cosinePower_re _ (by rw [Complex.normSq_eq_norm_sq,norm,one_pow]),
      Complex.mul_re,(pos _ _).2,zero_mul,sub_zero]
  have portion (i : SimpleClass C) :
      (q : ℝ) ≤ ∑ b, if X (i,b) = 1 then W (i,b) else 0 := by
    calc
      (q : ℝ) = ∑ b ∈ T, W (i,b) := by simp [W,w,← Complex.re_sum,← map_sum,weight]
      _ = ∑ b ∈ T, if X (i,b) = 1 then W (i,b) else 0 := Finset.sum_congr rfl fun b hb =>
        by simp [X,θ,support b hb]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun b _ _ => by split <;> simp [zero])
  have atom := Finset.sum_le_sum (s := Finset.univ) (fun i _ => portion i)
  rw [← Fintype.sum_prod_type (f := fun x => if X x = 1 then W x else 0)] at atom
  simp only [Finset.sum_const, Finset.card_univ,rank,nsmul_eq_mul,Nat.cast_ofNat] at atom
  exact ⟨W,X,zero,lower,totalW,power,atom⟩

/-- The squared-twist-one sector of rational weight in a full-degree
rank-four sphericalization has weight at most 7/16 before averaging. -/
theorem quartic_sector_weight_le (rank : Fintype.card (SimpleClass C) = 4)
    (degree : Module.finrank ℚ (signedDimensionField sd) = 4)
    (T : Finset (SimpleClass (Center (Cover sd)))) (q : ℚ)
    (support : ∀ b ∈ T, centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b = 1)
    (weight : ∑ b ∈ T, centerWeight (coverPivotal sd) b = (q : ℂ)) : (q : ℝ) ≤ 7/16 := by
  classical
  obtain ⟨τ,mom⟩ := full_degree_squared_twist_moments sd (degree.trans rank.symm)
  obtain ⟨W,X,zero,lower,totalW,power,atom⟩ := averaged_sector sd rank T q support weight 3 τ mom
  have first := power 1 (by decide) (by decide)
  have second := power 2 (by decide) (by decide)
  have third := power 3 (by decide) (by decide)
  have c₂ (x : ℝ) : RankThree.cosinePower 2 x = 2*x^2-1 := by simp [RankThree.cosinePower]; ring
  have c₃ (x : ℝ) : RankThree.cosinePower 3 x = 4*x^3-3*x := by simp [RankThree.cosinePower]; ring
  simp_rw [c₂] at second
  simp_rw [c₃] at third
  have bound := squared_moments_bound W X (q : ℝ) q zero lower totalW first second third (by linarith)
  linarith

/-- Corollary 3.6 for the squared twists: the fourth moment lowers the
unaveraged atom bound to 2/5 when the signed field does not contain √2. -/
theorem quartic_sector_weight_le_of_sqrt_two (rank : Fintype.card (SimpleClass C) = 4)
    (degree : Module.finrank ℚ (signedDimensionField sd) = 4)
    (outside : (Real.sqrt 2 : ℂ) ∉ signedDimensionField sd)
    (T : Finset (SimpleClass (Center (Cover sd)))) (q : ℚ)
    (support : ∀ b ∈ T, centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd) b = 1)
    (weight : ∑ b ∈ T, centerWeight (coverPivotal sd) b = (q : ℂ)) : (q : ℝ) ≤ 2/5 := by
  classical
  obtain ⟨τ,mom⟩ := four_squared_twist_moments sd (degree.trans rank.symm) outside
  obtain ⟨W,X,pos,_,total,power,atom⟩ := averaged_sector sd rank T q support weight 4 τ mom
  let K (x : ℝ) := (4*x^2 + 2*x - 1)^2
  have upper : ∑ i, W i*K (X i) = 40 := by
    calc
      _ = ∑ i, (5*W i + 8*(W i*RankThree.cosinePower 1 (X i)) +
          6*(W i*RankThree.cosinePower 2 (X i)) + 4*(W i*RankThree.cosinePower 3 (X i)) +
          2*(W i*RankThree.cosinePower 4 (X i))) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [K,RankThree.cosinePower]
        ring
      _ = 40 := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,total,
          power 1 (by decide) (by decide),power 2 (by decide) (by decide),
          power 3 (by decide) (by decide),power 4 (by decide) (by decide)]
        norm_num
  have point (i) : 25*(if X i = 1 then W i else 0) ≤ W i*K (X i) := by
    by_cases h : X i = 1
    · norm_num [K,h,mul_comm]
    · simp only [ite_eq_right h,mul_zero,K]
      exact mul_nonneg (pos i) (sq_nonneg _)
  have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  rw [← Finset.mul_sum,upper] at bound
  linarith

/-- The sum of the ordinary and signed reciprocal-square Casimir moments
is at most 7/8 in a quartic field, and at most 4/5 when √2 is absent. -/
theorem quartic_casimir_moment_budget (e : Fin 4 ≃ SimpleClass C)
    (degree : Module.finrank ℚ (signedDimensionField sd) = 4) :
    let m := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e)) +
      reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
    m ≤ 7/8 ∧ ((Real.sqrt 2 : ℂ) ∉ signedDimensionField sd → m ≤ 4/5) := by
  intro m
  obtain ⟨u,hu⟩ := tensorCasimirMoment_rational (ordinaryTensor e)
  obtain ⟨v,hv⟩ := tensorCasimirMoment_rational (signedTensor sd e)
  obtain ⟨T,tw,wt⟩ := casimir_forced_sector sd e
  let q := (u+v)/2
  have w : ∑ b ∈ T, centerWeight (coverPivotal sd) b = (q : ℂ) := by rw [wt,hu,hv]; simp [q]
  have rank : Fintype.card (SimpleClass C) = 4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  have value : m = 2*(q : ℝ) := by simp [m,hu,hv,q]; ring
  rw [value]
  constructor
  · linarith [quartic_sector_weight_le sd rank degree T q tw w]
  · intro outside
    linarith [quartic_sector_weight_le_of_sqrt_two sd rank degree outside T q tw w]

end CatLib.RankFour
