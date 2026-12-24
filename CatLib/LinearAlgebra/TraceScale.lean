/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:07:35 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceEntropy
public import CatLib.LinearAlgebra.PositiveTraceScale

/-! # Changing the scale of a finite trace

Multiplying a trace by a positive number changes all spectral
masses by that number. The singular expansion itself only depends
on the element, since the choice of spectral resolution is made
from a trace-independent predicate.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset WeightedLp
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
theorem WeightedLp.lp_scale {I E : Type*} [Fintype I] [NormedAddCommGroup E] {w : I → ℝ}
    (hw : ∀ i, 0 < w i) {r : ℝ} (p : 0 ≤ r) (a : ℝ) (f : I → E) :
    lp (fun i => r * w i) a f = r ^ a * lp w a f := by
  by_cases h : a = 0
  · rw [h,lp_zero,lp_zero,Real.rpow_zero,one_mul]
  have n := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hw i).le
    (Real.rpow_nonneg (norm_nonneg (f i)) a⁻¹))
  simp only [lp,h,↓reduceIte,mul_assoc,← mul_sum,Real.mul_rpow p n]

namespace IsPositiveTrace
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) {r : ℝ}

variable [FiniteDimensional ℂ A] (p : 0 < r)

theorem scale_expansion (x : A) : (ht.scale p).expansion x = ht.expansion x := rfl

theorem scale_size (x : A) : (ht.scale p).size x = r * ht.size x := by
  simp only [size,rangeProj,LinearMap.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

theorem scale_entropy (x : A) : (ht.scale p).entropy x = r * ht.entropy x := by
  simp only [entropy,PartialFrame.mass,LinearMap.smul_apply,smul_eq_mul,
    Complex.re_ofReal_mul,mul_neg,mul_sum,mul_assoc]
  rfl

theorem scale_schatten (a : ℝ) (x : A) :
    (ht.scale p).schatten a x = r ^ a * ht.schatten a x := by
  let D := ht.expansion x
  have m (i : D.Index) : D.frame.mass ((r : ℂ) • t) i = r * D.frame.mass t i := by
    rw [PartialFrame.mass,LinearMap.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]; rfl
  change lp (D.frame.mass ((r : ℂ) • t)) a D.coeff = r ^ a * lp (D.frame.mass t) a D.coeff
  rw [show D.frame.mass ((r : ℂ) • t) = _ from funext m]
  exact lp_scale (D.frame.mass_pos ht) p.le _ _

end IsPositiveTrace
end CatLib
