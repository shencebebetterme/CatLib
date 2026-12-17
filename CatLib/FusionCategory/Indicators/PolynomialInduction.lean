/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:32:26 +08:00
-/
module

public import CatLib.NumberTheory.FourthTwistPolynomial
public import CatLib.FusionCategory.Indicators.SimpleInductionMeasure
public import CatLib.FusionCategory.Indicators.HigherIndicator

/-! # Positive polynomials on the twist spectrum of central induction -/
@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The positive twist measure on the induction of any object, including its
total mass and all of its moments under a nonnegative dimension embedding. -/
theorem induction_twist_measure (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ}
    (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ)) (positive : ∀ j,0≤d j) (V : C) :
    let Z := centralInductionObj ℂ V
    let r := ribbonCenterOfSpherical ℂ p hs
    let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
    let w (b : SimpleClass (Center C)) := (Module.finrank ℂ (b.rep ⟶ Z):ℝ)*restrictedDimension d b
    let D := ∑ i,d i^2
    (∀ b,0≤w b) ∧ (∀ b,‖z b‖=1) ∧ (∑ b,w b)=(σ (pivotalDimension ℂ p V)).re*D ∧
      ∀ n : ℕ,(∑ b,(w b:ℂ)*z b^(n+1)) =
        (D:ℂ)*σ (LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (Vᘁ : C) n)) := by
  intro Z r z w
  let D := ∑ i,d i^2
  have Dval : σ (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep ^ 2)=(D:ℂ) := by
    simp only [D,map_sum,map_pow,val,Complex.ofReal_sum,Complex.ofReal_pow]
  have ht := centerBraidingTwist_induced p
  have moments (k : ℕ) : (∑ b,(w b:ℂ)*z b^k) =
      σ (ribbonTrace ℂ r Z (End.of (r.θ.hom.app Z)^k).asHom) := by
    rw [ribbonTrace_twist_pow ℂ r Z k,map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [centerDimension_eq_pivotalDimension p r ht]
    simp only [w,z,Complex.ofReal_mul,Complex.ofReal_natCast,map_mul,map_pow,map_natCast,
      restrictedDimension_eq p σ val]
    ring
  have nn (b) : 0≤w b := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (positive j)))
  have unit (b) : ‖z b‖=1 := by
    obtain ⟨k,pos,h⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    exact Complex.norm_eq_one_of_pow_eq_one (by simp only [z,←map_pow,h,map_one]) pos.ne'
  have zero : ribbonTrace ℂ r Z (𝟙 Z)=pivotalDimension ℂ p V*(∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2) := by
    rw [centerDimension_eq_pivotalDimension p r ht]
    change pivotalDimension ℂ p (inductionEnd V)=_
    rw [inductionEnd,pivotalDimension_biproduct,Finset.mul_sum]
    have dual (j : SimpleClass C) : pivotalDimension ℂ p (j.repᘁ:C)=pivotalDimension ℂ p j.rep :=
      congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs j.rep).symm
    simp_rw [pivotalDimension_tensor,dual]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have total : ∑ b,w b=(σ (pivotalDimension ℂ p V)).re*D := by
    have h := congrArg Complex.re (moments 0)
    simp only [pow_zero,mul_one,End.one_asHom,Complex.re_sum,Complex.ofReal_re] at h
    change ∑ b,w b=(σ (ribbonTrace ℂ r Z (𝟙 Z))).re at h
    simpa only [zero,map_mul,Dval,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h
  refine ⟨nn,unit,total,fun n => ?_⟩
  rw [moments,induction_twist_trace_rotation p hs r ht V n,map_mul,Dval]

/-- Proposition 4.1. For every object and every point of the unit circle,
a nonnegative trigonometric polynomial bounds the induction weight at that
point in terms of the higher indicators. This also allows a positive Galois
embedding of the simple dimensions. -/
theorem polynomial_induction_bound (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ}
    (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ)) (positive : ∀ j,0≤d j)
    (V : C) (ζ : ℂ) (circle : ‖ζ‖=1)
    (U : Finset (SimpleClass (Center C)))
    (at_twist : ∀ b∈U,σ (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b)=ζ)
    {n : ℕ} (a : ℝ) (c : Fin n → ℂ) (P : ℂ → ℝ)
    (formula : ∀ x, P x=a+2*∑ j,(c j*x^(j.val+1)).re)
    (nonneg : ∀ x, ‖x‖=1 → 0≤P x) :
    let Z := centralInductionObj ℂ V
    let ν (j : Fin n) := σ (LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (Vᘁ : C) j.val))
    P 1*(∑ b∈U,(Module.finrank ℂ (b.rep ⟶ Z):ℝ)*restrictedDimension d b) ≤
      (∑ i,d i^2)*(a*(σ (pivotalDimension ℂ p V)).re+2*∑ j,(c j*ζ⁻¹^(j.val+1)*ν j).re) := by
  intro Z ν
  let r := ribbonCenterOfSpherical ℂ p hs
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  let w (b : SimpleClass (Center C)) := (Module.finrank ℂ (b.rep ⟶ Z):ℝ)*restrictedDimension d b
  let D := ∑ i,d i^2
  obtain ⟨nn,unit,total,higher⟩ := induction_twist_measure p hs σ val positive V
  have ph := polynomial_twist_bound w z nn unit ζ circle U at_twist a c P formula nonneg
  change ∑ b,w b=_ at total
  change ∀ n : ℕ, (∑ b,(w b:ℂ)*z b^(n+1))=(D:ℂ)*_ at higher
  rw [total] at ph
  simp_rw [higher,mul_left_comm (c _*_) (D:ℂ),Complex.re_ofReal_mul,←Finset.mul_sum] at ph
  linarith only [ph]

end CatLib.FusionCenter
