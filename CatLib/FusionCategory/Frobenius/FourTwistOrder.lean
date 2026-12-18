/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:34:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitRestrictions
public import Mathlib.Data.Nat.Factorization.PrimePow

/-! # A prime-power obstruction at four induced twists

For self-dual simples the second indicator is a sign. Dividing the
quartic supported on the four twist values by the square of the
variable expresses one plus their product as an integral multiple of
the simple dimension. Its negative product can therefore have at
most one prime divisor in its order if the dimension is a nonunit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace TwistMoments
variable {J : Type*} [Fintype J] {w z : J → ℂ} {D d ν : ℂ}
  (h : TwistMoments w z D d ν)

include h in
theorem four (a b c t : ℂ)
    (cover : ∀ j, w j ≠ 0 → z j = a ∨ z j = b ∨ z j = c ∨ z j = t)
    (sign : ν = 1 ∨ ν = -1) (realD : conj D = D) :
    (1 + a*b*c*t) * ν = -(a*b + a*c + a*t + b*c + b*t + c*t) * d := by
  have inv : ∑ j, w j * conj (z j) = 0 := by
    simpa only [map_sum,map_mul,h.realWeight,map_zero] using congrArg (starRingEnd ℂ) h.first
  have coeff (j) (hj : w j ≠ 0) :
      z j ^ 2 + a*b*c*t * conj (z j) ^ 2 =
      (a+b+c+t)*z j - (a*b+a*c+a*t+b*c+b*t+c*t) +
        (a*b*c+a*b*t+a*c*t+b*c*t)*conj (z j) := by
    obtain ⟨n,hn,e⟩ := (h.torsion j).exists_pow_eq_one
    have u : z j * conj (z j) = 1 := by
      rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one e hn.ne',Complex.ofReal_one,one_pow]
    rcases cover j hj with rfl | rfl | rfl | rfl
    · linear_combination (b*c*t*conj (z j) - b*c-b*t-c*t)*u
    · linear_combination (a*c*t*conj (z j) - a*c-a*t-c*t)*u
    · linear_combination (a*b*t*conj (z j) - a*b-a*t-b*t)*u
    · linear_combination (a*b*c*conj (z j) - a*b-a*c-b*c)*u
  have inv2 : ∑ j, w j * conj (z j) ^ 2 = D * ν := by
    have r : conj ν = ν := by rcases sign with e|e <;> simp [e]
    simpa only [map_sum,map_mul,map_pow,h.realWeight,r,realD] using congrArg (starRingEnd ℂ) h.second
  have eq : (∑ j, w j * z j ^ 2) + a*b*c*t * ∑ j, w j * conj (z j) ^ 2 =
      (a+b+c+t)*(∑ j, w j * z j) - (a*b+a*c+a*t+b*c+b*t+c*t)*(∑ j, w j) +
        (a*b*c+a*b*t+a*c*t+b*c*t)*∑ j, w j * conj (z j) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases zero : w j = 0
    · simp [zero]
    linear_combination w j * coeff j zero
  rw [h.second,inv2,h.first,h.mass,inv] at eq
  apply mul_left_cancel₀ h.nz
  linear_combination eq

end TwistMoments

private theorem quotient_power {η d : ℂ} (ih : IsIntegral ℤ η)
    (hd : IsIntegral ℤ ((1-η)/d)) (n : ℕ) : IsIntegral ℤ ((1-η^n)/d) := by
  induction n with
  | zero => simp; exact isIntegral_zero
  | succ n h =>
    rw [show 1-η^(n+1) = (1-η^n) + η^n*(1-η) by ring,add_div,mul_div_assoc]
    exact h.add ((ih.pow n).mul hd)

theorem order_prime_division {η d : ℂ} (ih : IsIntegral ℤ η)
    (hd : IsIntegral ℤ ((1-η)/d)) {p : ℕ} (hp : p ∈ (orderOf η).primeFactors) :
    IsIntegral ℤ ((p : ℂ)/d) := by
  obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
  let a := η ^ (orderOf η / p)
  have ord : orderOf a = p := orderOf_pow_orderOf_div nz dvd
  have ne : a ≠ 1 := by intro h; rw [h,orderOf_one] at ord; exact prime.ne_one ord.symm
  have pow : a ^ p = 1 := ord ▸ pow_orderOf_eq_one a
  have zero : ∑ i ∈ Finset.range p, a ^ i = 0 := by
    apply (mul_eq_zero.mp ((geom_sum_mul a p).trans (sub_eq_zero.mpr pow))).resolve_right
    exact sub_ne_zero.mpr ne
  have e : ∑ i ∈ Finset.range p, (1-a^i) = (p : ℂ) := by simp [Finset.sum_sub_distrib,zero]
  rw [← e,Finset.sum_div]
  exact IsIntegral.sum _ fun i _ => quotient_power (ih.pow _) (quotient_power ih hd _) i

theorem primePower_of_quotient {η d : ℂ} (ih : IsIntegral ℤ η)
    (hd : IsIntegral ℤ ((1-η)/d)) (nonunit : ¬ IsIntegral ℤ (1/d)) :
    (orderOf η).primeFactors.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  by_contra h
  have cop := (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
    (Nat.mem_primeFactors.mp hq).1).mpr h
  have bez : (1 : ℂ) = p * (p.gcdA q : ℂ) + q * (p.gcdB q : ℂ) := by
    have e := Nat.gcd_eq_gcd_ab p q
    rw [cop.gcd_eq_one] at e
    exact_mod_cast e
  apply nonunit
  rw [bez,add_div,mul_div_right_comm,mul_div_right_comm (q : ℂ)]
  exact ((order_prime_division ih hd hp).mul (isIntegral_intCast _)).add
    ((order_prime_division ih hd hq).mul (isIntegral_intCast _))


attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- If four twists suffice, the negative of their product is one or
has prime-power order. In the latter case the simple dimension divides
the underlying rational prime in the algebraic integers. -/
theorem four_twist_order (p : PivotalStructure C) (hs : p.IsSpherical)
    (i : SimpleClass C) (unit : i ≠ fusionUnitClass ℂ) (e : i.rep ≅ i.repᘁ)
    (nonunit : ¬ IsIntegral ℤ (1 / pivotalDimension ℂ p i.rep))
    {a b c t : ℂ} (ha : a ∈ spectrum p hs i) (hb : b ∈ spectrum p hs i)
    (hc : c ∈ spectrum p hs i) (ht : t ∈ spectrum p hs i)
    (cover : ∀ z ∈ spectrum p hs i, z = a ∨ z = b ∨ z = c ∨ z = t) :
    let n := orderOf (-(a*b*c*t))
    (n = 1 ∨ IsPrimePow n) ∧
      ∀ q ∈ n.primeFactors, IsIntegral ℤ ((q : ℂ) / pivotalDimension ℂ p i.rep) := by
  let n := orderOf (-(a*b*c*t))
  let d := pivotalDimension ℂ p i.rep
  have nz : d ≠ 0 := fun h => nonunit (by change IsIntegral ℤ (1/d); rw [h,div_zero]; exact isIntegral_zero)
  have h := induction_moments p hs i unit
  have facts {z : ℂ} (hz : z ∈ spectrum p hs i) : IsOfFinOrder z ∧ IsIntegral ℤ z := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨h.torsion j,h.integral j⟩
  obtain ⟨ta,ia⟩ := facts ha
  obtain ⟨tb,ib⟩ := facts hb
  obtain ⟨tc,ic⟩ := facts hc
  obtain ⟨tt,it⟩ := facts ht
  have sign := secondIndicator_selfDual p i.rep e
  have eq := h.four a b c t (by
    intro j hj
    apply cover
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro zero
    exact hj (by simp [zero])) sign (by simp only [map_sum,map_pow,sphericalDimension_real p hs])
  have hd : IsIntegral ℤ ((1 - -(a*b*c*t))/d) := by
    have s := ((((((ia.mul ib).add (ia.mul ic)).add (ia.mul it)).add
      (ib.mul ic)).add (ib.mul it)).add (ic.mul it)).neg
    rw [sub_neg_eq_add]
    change _ = _ * d at eq
    rcases sign with pos | neg
    · rw [pos,mul_one] at eq
      rw [eq,mul_div_cancel_right₀ _ nz]
      exact s
    · rw [neg,mul_neg_one] at eq
      rw [← neg_neg (1+a*b*c*t),eq,← neg_mul,mul_div_cancel_right₀ _ nz]
      exact s.neg
  have ih := (((ia.mul ib).mul ic).mul it).neg
  refine ⟨?_,fun _ hq => order_prime_division ih hd hq⟩
  have neg : IsOfFinOrder (-1 : ℂ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩
  have pos : 0 < n := orderOf_pos_iff.mpr (by
    simpa only [neg_one_mul] using neg.mul (((ta.mul tb).mul tc).mul tt))
  by_cases one : n = 1
  · exact Or.inl one
  exact Or.inr (isPrimePow_iff_card_primeFactors_eq_one.mpr
    (Nat.le_antisymm (primePower_of_quotient ih hd nonunit)
      (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (show 1 < n by omega)))))

end CatLib.Frobenius.Tower
