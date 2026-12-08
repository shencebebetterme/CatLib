module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticGaloisMeasure
public import CatLib.Classification.RankFour.QuarticTwistMass
public import CatLib.Classification.RankFour.QuarticField

/-! # The positive quartic twist measure and its two distinguished atoms -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- One positive measure realizes the alternating moments, has finite
root-of-unity support, and contains both forced atoms at their required weights. -/
theorem quartic_positive_twist_measure (e : Fin 4 ≃ SimpleClass C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 4)
    (ns : ¬AdmitsSphericalStructure C) :
    let u := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
    let v := (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
    ∃ n : ℕ, ∃ w : Fin n × SimpleClass (Center (Cover sd)) → ℝ,
      ∃ z : Fin n × SimpleClass (Center (Cover sd)) → ℂ,
        (∀ x, 0 ≤ w x) ∧ (∀ x, IsOfFinOrder (z x)) ∧ (∑ x, w x) = 4 ∧
        2*u+v ≤ (∑ x, if z x=1 then w x else 0) ∧ v ≤ (∑ x, if z x = -1 then w x else 0) ∧
        ∀ k, 0 < k → signedDimensionField sd ⊓ indicatorValueField ℂ k = ⊥ →
          (∑ x, w x*(z x^k).re) = if Even k then 1 else 1/2 := by
  intro u v
  let rank := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  let : IsGalois ℚ (signedDimensionField sd) := (signed_quartic_field_abelian sd rank degree).1
  have full : Module.finrank ℚ (signedDimensionField sd)=4 := by
    rw [signedDimensionField_eq_perron sd (degree.trans rank.symm),degree]
  obtain ⟨n,hn,γ,mom⟩ := quartic_measure_of_disjoint sd rank full
  let p := coverPivotal sd
  let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
  let factor := 4/(n : ℝ)
  let B := SimpleClass (Center (Cover sd))
  let W (i : Fin n) (b : B) := (γ i (centerWeight p b)).re
  let Z (i : Fin n) (b : B) := γ i (twistScalar ℂ r b)
  let w (x : Fin n × B) := factor * W x.1 x.2
  let z (x : Fin n × B) := Z x.1 x.2
  obtain ⟨mass,nonneg,_⟩ := centerMeasure_properties p (coverPivotal_spherical sd)
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have scale : factor*(n:ℝ)=4 := div_mul_cancel₀ _ pos.ne'
  have posScale : 0 ≤ factor := div_nonneg (by norm_num) pos.le
  have atom (d : ℂ) (t : ℝ) (condition : ∀ i, t/4 ≤ ∑ b, if Z i b=d then W i b else 0) :
      t ≤ ∑ x, if z x=d then w x else 0 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => condition i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    calc
      t = factor*((n : ℝ)*(t/4)) := by rw [←mul_assoc,scale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h posScale
      _ = _ := by
        simp only [z,w,Fintype.sum_prod_type,Finset.mul_sum,mul_ite,mul_zero]
  refine ⟨n,w,z,fun x => mul_nonneg posScale (nonneg _ _).1,fun x => ?_,?_,?_,?_,fun k hk dis => ?_⟩
  · obtain ⟨k,hk,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r x.2 (Vafa.simpleTwist_isOfFinOrder ℂ r x.2))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by
      change (γ x.1 (twistScalar ℂ r x.2))^k = 1
      rw [←map_pow,eq,map_one]⟩
  · simp only [w,W,Fintype.sum_prod_type,← Finset.mul_sum,← Complex.re_sum,← map_sum,mass,map_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Complex.natCast_re,scale]
  · apply atom 1 (2*u+v)
    exact fun i => (quartic_twist_mass sd e degree ns (γ i)).1
  · apply atom (-1) v
    exact fun i => (quartic_twist_mass sd e degree ns (γ i)).2
  · have h := congrArg Complex.re (mom k hk dis)
    have coef : ((factor : ℝ) : ℂ) = 4/(n:ℂ) := by simp [factor]
    rw [←coef,Complex.re_ofReal_mul] at h
    change factor * (∑ i, ∑ b, γ i (centerWeight p b) * γ i (twistScalar ℂ r b)^k).re =
      (if Even k then (1:ℂ) else 1/2).re at h
    simp only [Complex.re_sum,Complex.mul_re,fun i b => (nonneg (γ i) b).2,zero_mul,sub_zero] at h
    simp only [w,z,W,Z,Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum]
    simpa only [apply_ite Complex.re,Complex.one_re,Complex.div_ofNat_re] using h

end CatLib.RankFour
