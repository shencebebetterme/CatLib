/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:42:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourTwistParity
public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Grading.TensorOrder

/-! # The third moment for a generator of degree two

There are no cubic invariant tensors. For a four-point spectrum the
first and third moments therefore force the odd coefficients of the
quartic to vanish. When the product is minus one, the second moment
then identifies the polynomial as T⁴ − 1.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace TwistMoments
variable {J : Type*} [Fintype J] {w z : J → ℂ} {D d ν : ℂ}
    (h : TwistMoments w z D d ν)
include h

theorem third_relation {a b c t : ℂ}
    (cover : ∀ j, w j ≠ 0 → z j = a ∨ z j = b ∨ z j = c ∨ z j = t)
    (zero : ∑ j, w j * z j ^ 3 = 0) :
    (a+b+c+t)*ν + (a*b*c+a*b*t+a*c*t+b*c*t)*d = 0 := by
  have inv : ∑ j, w j * conj (z j) = 0 := by
    simpa only [map_sum,map_mul,h.realWeight,map_zero] using congrArg (starRingEnd ℂ) h.first
  have eq : (∑ j, w j * z j ^ 3) + a*b*c*t * ∑ j, w j * conj (z j) =
      (a+b+c+t)*(∑ j, w j * z j ^ 2) -
      (a*b+a*c+a*t+b*c+b*t+c*t)*(∑ j, w j * z j) +
      (a*b*c+a*b*t+a*c*t+b*c*t)*∑ j, w j := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases vanish : w j = 0
    · simp [vanish]
    obtain ⟨n,hn,e⟩ := (h.torsion j).exists_pow_eq_one
    have u : z j * conj (z j) = 1 := by
      rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one e hn.ne',Complex.ofReal_one,one_pow]
    rcases cover j vanish with rfl | rfl | rfl | rfl
    · linear_combination w j * b*c*t*u
    · linear_combination w j * a*c*t*u
    · linear_combination w j * a*b*t*u
    · linear_combination w j * a*b*c*u
  rw [zero,inv,h.second,h.first,h.mass] at eq
  apply mul_left_cancel₀ h.nz
  linear_combination -eq

omit h in
theorem even_coefficients {s r P : ℂ} (eq : s*ν + r*d = 0)
    (dual : r = P * conj s) (unit : P * conj P = 1) (real : conj d = d)
    (sign : ν = 1 ∨ ν = -1) (nonunit : ¬ IsIntegral ℤ (1/d)) : s = 0 ∧ r = 0 := by
  have one : ν ^ 2 = 1 := by rcases sign with e|e <;> simp [e]
  have fixed : conj ν = ν := by rcases sign with e|e <;> simp [e]
  have rev : P * conj r = s := by rw [dual,map_mul,starRingEnd_self_apply,← mul_assoc,unit,one_mul]
  have other := congrArg (starRingEnd ℂ) eq
  rw [map_add,map_mul,map_mul,fixed,real,map_zero] at other
  have prod : s * (d^2 - 1) = 0 := by
    linear_combination -ν*eq + P*d*other + s*one + ν*d*dual - d^2*rev
  have val : s = 0 := by
    rcases mul_eq_zero.mp prod with e|e
    · exact e
    exfalso
    apply nonunit
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [div_pow,sub_eq_zero.mp e,one_pow,div_one]
    exact isIntegral_one
  exact ⟨val,by simp [dual,val]⟩

theorem fourth_roots {a b c t : ℂ}
    (cover : ∀ j, w j ≠ 0 → z j = a ∨ z j = b ∨ z j = c ∨ z j = t)
    (zero : ∑ j, w j * z j ^ 3 = 0)
    (prod : a*b*c*t = -1)
    (ua : a * conj a = 1) (ub : b * conj b = 1) (uc : c * conj c = 1) (ut : t * conj t = 1)
    (realD : conj D = D) (real : conj d = d) (sign : ν = 1 ∨ ν = -1)
    (nonunit : ¬ IsIntegral ℤ (1/d)) :
    ∀ x, x = a ∨ x = b ∨ x = c ∨ x = t → x ^ 4 = 1 := by
  have dual : a*b*c+a*b*t+a*c*t+b*c*t = -1 * conj (a+b+c+t) := by
    simp only [map_add]
    linear_combination (conj a + conj b + conj c + conj t) * prod -
      b*c*t*ua - a*c*t*ub - a*b*t*uc - a*b*c*ut
  obtain ⟨s,r⟩ := even_coefficients (h.third_relation cover zero) dual (by simp) real sign nonunit
  have mid := h.four a b c t cover sign realD
  rw [prod,add_neg_cancel,zero_mul] at mid
  have nz : d ≠ 0 := fun e => nonunit (by rw [e,div_zero]; exact isIntegral_zero)
  have e2 := neg_eq_zero.mp ((mul_eq_zero.mp mid.symm).resolve_right nz)
  intro x hx
  have vanish : (x-a)*(x-b)*(x-c)*(x-t) = 0 := by rcases hx with e|e|e|e <;> simp [e]
  linear_combination vanish + x^3*s - x^2*e2 + x*r - prod

end TwistMoments


variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem no_cubic_of_order_two (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (gen : IsTensorGenerator i.rep) (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2) :
    ∀ f : 𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3, f = 0 := by
  intro f
  by_contra h
  let γ := fusionUniversalGrading ℂ C
  have hx : γ.component ℂ C (γ.degree (SimpleClass.of i.rep)) (i.repᘁ : C) :=
    (γ.component ℂ C _).prop_of_iso (SimpleClass.repOfIso i.rep ≪≫ e)
      ((γ.component_simple_rep _ _).mpr rfl)
  have ord : orderOf (γ.degree (SimpleClass.of i.rep)) = 2 :=
    (orderOf_eq_card_of_zpowers_eq_top (gen.zpowers_degree ℂ)).trans two
  have bad := γ.orderOf_dvd_of_unit_map hx h
  rw [ord] at bad
  exact (by decide : ¬ (2 : ℕ) ∣ 3) bad

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)

theorem third_moment_zero (i : SimpleClass C)
    (none : ∀ f : 𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3, f = 0) :
    ∑ b : SimpleClass (Center C), ((restrictionCoeff ℂ (Center.forget C) i b : ℂ) *
      pivotalDimension ℂ p b.rep.1) * twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b ^ 3 = 0 := by
  let r := ribbonCenterOfSpherical ℂ p hs
  let ht := centerBraidingTwist_induced p
  let I := (inductionAdjunction (C := C) ℂ).1
  have z : cyclicRotationLinear ℂ p (i.repᘁ : C) 2 = 0 :=
    LinearMap.ext fun f => none _
  have tr := induction_twist_trace_rotation p hs r ht i.rep 2
  dsimp only at tr
  rw [z,map_zero,mul_zero,ribbonTrace_twist_pow] at tr
  refine Eq.trans ?_ tr
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [centerDimension_eq_pivotalDimension p r ht,
    show Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ i.rep) =
      restrictionCoeff ℂ (Center.forget C) i b from
        adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2 i b]
  change _ = _ * twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b ^ 3 * _
  ring

/-- The four-point spectrum must consist of fourth roots when the
third invariant space vanishes and the twist product is minus one. -/
theorem fourth_roots_of_no_cubic (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (unit : i ≠ fusionUnitClass ℂ) (nonunit : ¬ IsIntegral ℤ (1 / pivotalDimension ℂ p i.rep))
    (none : ∀ f : 𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3, f = 0)
    {a b c t : ℂ} (ha : a ∈ spectrum p hs i) (hb : b ∈ spectrum p hs i)
    (hc : c ∈ spectrum p hs i) (ht : t ∈ spectrum p hs i)
    (cover : ∀ z ∈ spectrum p hs i, z = a ∨ z = b ∨ z = c ∨ z = t)
    (prod : a*b*c*t = -1) :
    ∀ x ∈ spectrum p hs i, x ^ 4 = 1 := by
  have h := induction_moments p hs i unit
  have circle {x : ℂ} (hx : x ∈ spectrum p hs i) : x * conj x = 1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,hn,pow⟩ := (h.torsion j).exists_pow_eq_one
    rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one pow hn.ne',Complex.ofReal_one,one_pow]
  intro x hx
  apply h.fourth_roots _ (third_moment_zero p hs i none) prod (circle ha) (circle hb)
    (circle hc) (circle ht) (by simp only [map_sum,map_pow,sphericalDimension_real p hs])
    (sphericalDimension_real p hs _) (secondIndicator_selfDual p i.rep e) nonunit x (cover x hx)
  intro j hj
  apply cover
  refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
  intro zero
  exact hj (by simp [zero])


/-- In the weakly integral case, four twists above a counterexample
in degree two must all be fourth roots of unity. -/
theorem roots_of_four (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (gen : IsTensorGenerator i.rep) (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (count : (spectrum p hs i).card = 4)
    (fail : ¬ IsIntegral ℤ ((∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) /
      pivotalDimension ℂ p i.rep)) :
    ∀ x ∈ spectrum p hs i, x ^ 4 = 1 := by
  have nonunit : ¬ IsIntegral ℤ (1 / pivotalDimension ℂ p i.rep) := by
    intro h
    apply fail
    have di : IsIntegral ℤ (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) :=
      (sphericalDimensionInteger p).property
    simpa only [← mul_div_assoc,mul_one] using di.mul h
  have unit : i ≠ fusionUnitClass ℂ := by
    intro eq
    have d : pivotalDimension ℂ p i.rep = 1 := by
      rw [eq]
      exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
        (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    exact nonunit (by rw [d,div_one]; exact isIntegral_one)
  obtain ⟨a,b,c,t,_,_,_,_,_,_,val⟩ := Finset.card_eq_four.mp count
  have cover : ∀ z ∈ spectrum p hs i, z = a ∨ z = b ∨ z = c ∨ z = t := by simp [val]
  have ha : a ∈ spectrum p hs i := by simp [val]
  have hb : b ∈ spectrum p hs i := by simp [val]
  have hc : c ∈ spectrum p hs i := by simp [val]
  have ht : t ∈ spectrum p hs i := by simp [val]
  have prod := (four_test_of_failure p hs i e fail).product p hs weak unit e ha hb hc ht cover
  exact fourth_roots_of_no_cubic p hs i e unit nonunit (no_cubic_of_order_two i e gen two)
    ha hb hc ht cover prod

/-- An unconditional divisibility criterion for weakly integral
categories generated by a self-dual simple of degree two. -/
theorem of_four_twists (i : SimpleClass C) (e : i.rep ≅ i.repᘁ)
    (gen : IsTensorGenerator i.rep) (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (count : (spectrum p hs i).card = 4)
    (other : ∃ x ∈ spectrum p hs i, x ^ 4 ≠ 1) :
    IsIntegral ℤ ((∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) /
      pivotalDimension ℂ p i.rep) := by
  by_contra fail
  obtain ⟨x,hx,ne⟩ := other
  exact ne (roots_of_four p hs i e gen weak two count fail x hx)

end CatLib.Frobenius.Tower
