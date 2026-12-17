/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:12:38 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicUnitSigns

/-! # Positivity of the corrected cubic trace weights -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

omit [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
/-- The correction of an unsquared central dimension is a rational
scalar, explicitly the signed rational character divided by six times
its formal codegree. -/
theorem cubic_correction_decomposition {P : Parameters} (F : Parameters.CubicFrame P
    (fun i => positiveLiftDimension sd (e i))) (B : SimpleClass (Center (Cover sd))) :
    ∃ q : ℚ,(∑ i,(cubicRestriction sd e B i:ℂ)*F.correctedRow i)=
      cubicCentralDimension sd B + (q:ℂ) := by
  let w := cubicRestriction sd e B
  let d (i : Fin 4) := positiveLiftDimension sd (e i)
  let g := ∑ i,(F.r i:ℚ)^2
  refine ⟨(∑ i,(w i:ℚ)*F.r i)/(6*g),?_⟩
  have dim : pivotalDimension ℂ (coverPivotal sd) B.rep.1 = ∑ i,(w i:ℂ)*d i := by
    simpa [w,cubicRestriction,d] using fixed_restriction_dimension sd e B
  have mass : ∑ i,d i^2=signedSquaredDimension sd := e.sum_comp (fun i => positiveLiftDimension sd i^2)
  rw [cubicCentralDimension,dim,←mass]
  simp only [Parameters.CubicFrame.correctedRow,g,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_intCast,Rat.cast_ofNat,Finset.sum_div]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by dsimp [w,d];ring

omit [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
/-- The corrected weight is the sum of the squares of the three conjugate
dimensions, minus one third of their squared sum, plus the contribution
from the signed unit multiplicity. -/
theorem cubic_trace_weight_formula {P : Parameters} (F : Parameters.CubicFrame P
    (fun i => positiveLiftDimension sd (e i))) (B : SimpleClass (Center (Cover sd)))
    (σ : Fin 3 ≃ (adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i))) →ₐ[ℚ] ℂ))
    (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ))
    (lift : ∀ i (x : adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))),τ i x=σ i x) :
    let a i := (τ i (cubicCentralDimension sd B)).re
    (∑ i,(τ i (cubicCorrectedWeight sd e F B)).re)=(∑ i,a i^2) -
      (∑ i,a i)^2/3 + (cubicRestriction sd e B 0:ℝ)*(∑ i,a i)/6 := by
  intro a
  let w := cubicRestriction sd e B
  obtain ⟨q,eq⟩ := cubic_correction_decomposition sd e F B
  have sum : (∑ i,τ i (∑ j,(w j:ℂ)*F.correctedRow j))=(w 0:ℂ)/2 := by
    simp only [map_sum,map_mul,map_intCast]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,F.corrected_columns σ τ lift]
    simp only [ite_div,zero_div,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  have qsum : (∑ i,a i)+3*q=(w 0:ℝ)/2 := by
    have h := congrArg Complex.re sum
    change (∑ i,τ i (∑ j,(cubicRestriction sd e B j:ℂ)*F.correctedRow j)).re=_ at h
    rw [eq] at h
    dsimp only [a]
    simp only [map_add,map_ratCast,Complex.re_sum,Complex.add_re,Complex.ratCast_re,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.div_ofNat_re,Complex.intCast_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
    norm_num at h
    exact h
  have part (i) : (τ i (cubicCorrectedWeight sd e F B)).re=a i^2+(q:ℝ)*a i := by
    rw [cubicCorrectedWeight,eq,map_mul,map_add,map_ratCast,Complex.mul_re,
      Complex.conj_eq_iff_im.mp (cubicCentralDimension_real sd (τ i) B)]
    simp only [Complex.add_re,Complex.ratCast_re,mul_zero,sub_zero]
    change (a i+q)*a i=_
    ring
  simp only [part,Finset.sum_add_distrib,←Finset.mul_sum]
  linear_combination (∑ i,a i)/3*qsum

/-- The corrected measure is positive at every actual central simple. -/
theorem cubic_trace_weight_nonneg {P : Parameters} (F : Parameters.CubicFrame P
    (fun i => positiveLiftDimension sd (e i))) (hu : e 0=fusionUnitClass ℂ)
    (B : SimpleClass (Center (Cover sd)))
    (σ : Fin 3 ≃ (adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i))) →ₐ[ℚ] ℂ))
    (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ))
    (lift : ∀ i (x : adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))),τ i x=σ i x) :
    0≤∑ i,(τ i (cubicCorrectedWeight sd e F B)).re := by
  rw [cubic_trace_weight_formula sd e F B σ τ lift]
  let a i := (τ i (cubicCentralDimension sd B)).re
  have sign : 0≤(cubicRestriction sd e B 0:ℝ)*(∑ i,a i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => cubic_unit_sign_dimension sd e hu B (τ i)
  change 0≤(∑ i,a i^2)-(∑ i,a i)^2/3+(cubicRestriction sd e B 0:ℝ)*(∑ i,a i)/6
  rw [Fin.sum_univ_three] at sign
  simp only [Fin.sum_univ_three]
  nlinarith only [sign,sq_nonneg (a 0-a 1),sq_nonneg (a 0-a 2),sq_nonneg (a 1-a 2)]

end CatLib.RankFour
