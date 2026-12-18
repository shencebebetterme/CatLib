/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:06:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorDivisor

/-! # Quartic elimination of twist moments after reduction -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open Finset
open scoped Classical ComplexConjugate

namespace TwistMoments
variable {ι : Type*} [Fintype ι] {w z : ι → ℂ} {G d ν : ℂ}

theorem four_divisor (h : TwistMoments w z G d ν) (a b c t : ℂ) (x : ℂ)
    (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (ic : IsIntegral ℤ c) (it : IsIntegral ℤ t)
    (mass : IsIntegral ℤ (G * d / x)) (real : conj (G*ν) = G*ν)
    (outside : ∀ j, z j ≠ a → z j ≠ b → z j ≠ c → z j ≠ t → IsIntegral ℤ (w j / x)) :
    IsIntegral ℤ ((1 + a*b*c*t) * (G*ν) / x) := by
  have inv : ∑ j, w j * conj (z j) = 0 := by
    simpa only [map_sum,map_mul,h.realWeight,map_zero] using congrArg (starRingEnd ℂ) h.first
  have coeff (j) (hj : z j = a ∨ z j = b ∨ z j = c ∨ z j = t) :
      z j ^ 2 + a*b*c*t * conj (z j) ^ 2 =
      (a+b+c+t)*z j - (a*b+a*c+a*t+b*c+b*t+c*t) +
        (a*b*c+a*b*t+a*c*t+b*c*t)*conj (z j) := by
    obtain ⟨n,hn,e⟩ := (h.torsion j).exists_pow_eq_one
    have u : z j * conj (z j) = 1 := by
      rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one e hn.ne',Complex.ofReal_one,one_pow]
    rcases hj with rfl | rfl | rfl | rfl
    · linear_combination (b*c*t*conj (z j) - b*c-b*t-c*t)*u
    · linear_combination (a*c*t*conj (z j) - a*c-a*t-c*t)*u
    · linear_combination (a*b*t*conj (z j) - a*b-a*t-b*t)*u
    · linear_combination (a*b*c*conj (z j) - a*b-a*c-b*c)*u
  have inv2 : ∑ j, w j * conj (z j) ^ 2 = G * ν := by
    rw [← real,← h.second]
    simp only [map_sum,map_mul,map_pow,h.realWeight]
  let A := a+b+c+t
  let B := a*b+a*c+a*t+b*c+b*t+c*t
  let E := a*b*c+a*b*t+a*c*t+b*c*t
  let P := a*b*c*t
  have a' : IsIntegral ℤ A := ((ia.add ib).add ic).add it
  have b' : IsIntegral ℤ B := (((((ia.mul ib).add (ia.mul ic)).add (ia.mul it)).add
    (ib.mul ic)).add (ib.mul it)).add (ic.mul it)
  have e' : IsIntegral ℤ E := ((((ia.mul ib).mul ic).add ((ia.mul ib).mul it)).add
    ((ia.mul ic).mul it)).add ((ib.mul ic).mul it)
  have p' : IsIntegral ℤ P := ((ia.mul ib).mul ic).mul it
  have good : IsIntegral ℤ (((∑ j, w j * z j ^ 2) + P * ∑ j, w j * conj (z j)^2 -
      (A * (∑ j, w j * z j) - B * (∑ j, w j) + E * ∑ j, w j * conj (z j))) / x) := by
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    rw [sum_div]
    apply IsIntegral.sum
    intro j _
    have iz := h.integral j
    have iz' : IsIntegral ℤ (conj (z j)) := iz.map (starRingEnd ℂ).toIntAlgHom
    by_cases hj : z j = a ∨ z j = b ∨ z j = c ∨ z j = t
    · have eq : w j * z j ^ 2 + P * (w j * conj (z j)^2) =
          A * (w j * z j) - B * w j + E * (w j * conj (z j)) := by
        unfold A B E P
        linear_combination w j * coeff j hj
      rw [eq,sub_self,zero_div]
      exact isIntegral_zero
    push Not at hj
    have iw := outside j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    convert iw.mul (((iz.pow 2).add (p'.mul (iz'.pow 2))).sub
      (((a'.mul iz).sub b').add (e'.mul iz'))) using 1
    ring
  rw [h.second,inv2,h.first,h.mass,inv] at good
  convert good.sub (b'.mul mass) using 1
  unfold P
  ring

end TwistMoments
end CatLib.Frobenius.Tower
