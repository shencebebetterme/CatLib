/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:25:25 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierRegions
public import CatLib.FusionRing.Analysis.Biprojection

/-! # Norms on biprojections

The conjugate lower bound in Theorem 4.6 of Liu–Palcoux–Wu is
attained at the full biprojection for `p = q = ∞`. The lower
bound with the same exponents fails on every nontrivial standard
fusion bialgebra, including commutative ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open WeightedLp Finset
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 550000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {a b : ℝ}
local notation "μ" => Complex.re (P.integral 1)
local notation "s" => P.trace_positive.schatten

namespace Biprojection
variable {x : I → ℂ} (hx : P.Biprojection x)
include hx

theorem norm (ha : a ∈ Set.Icc (0 : ℝ) 1) : P.lpNorm a x = P.size x ^ a := by
  have h := hx.projection
  rw [← P.function_norm ha,P.integral_positive.schatten_partial (by
      rw [show star x = _ from h.isSelfAdjoint,h.isIdempotentElem.eq,h.isIdempotentElem.eq])
      hx.nonzero ha,show star x = _ from h.isSelfAdjoint,h.isIdempotentElem.eq,
    ← P.projection_integral h,Complex.ofReal_re]

theorem fourier_norm [FiniteDimensional ℂ A] (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    s a (P.fourier x) = P.size x ^ (1-a) := by
  have h := hx.dual_projection
  have n : P.dualProj x ≠ 0 := fun z => inv_ne_zero (P.size_ne hx.nonzero)
    (hx.trace_dual.symm.trans ((congrArg P.trace z).trans (map_zero _)))
  have p := P.size_pos hx.nonzero
  rw [hx.fourier_eq,P.trace_positive.schatten_smul ha,P.trace_positive.schatten_partial (by
      rw [show star (P.dualProj x) = _ from h.isSelfAdjoint,h.isIdempotentElem.eq,
        h.isIdempotentElem.eq]) n ha,
    show star (P.dualProj x) = _ from h.isSelfAdjoint,h.isIdempotentElem.eq,
    hx.trace_dual,← Complex.ofReal_inv,Complex.ofReal_re,
    Complex.norm_of_nonneg p.le,Real.inv_rpow p.le,Real.rpow_sub p,Real.rpow_one,div_eq_mul_inv]

end Biprojection

variable (P)

theorem full_biprojection (m : P.weights.Multiplicative) : P.Biprojection 1 := by
  let : Nonempty I := ⟨P.unit⟩
  obtain ⟨c,p,_,e,hp,_⟩ := P.dualJones_of_multiplicative m
  exact ⟨(IsStarProjection.one _),one_ne_zero,c,p,hp,e⟩

theorem full_size : P.size 1 = μ := by
  rw [← P.projection_integral (IsStarProjection.one _),Complex.ofReal_re]

theorem one_lt_mass [Nontrivial I] : 1 < μ := by
  obtain ⟨i,hi⟩ := exists_ne P.unit
  rw [P.mass_eq,Complex.re_sum]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [← sum_erase_add _ _ (mem_univ P.unit),P.weight_unit,one_pow]
  exact lt_add_of_pos_left _ (sum_pos (fun j _ => P.measure_pos j)
    ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)

variable [FiniteDimensional ℂ A]

theorem dualFourier_sharp (m : P.weights.Multiplicative) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : a ≤ 1/2) (k : a+b ≤ 1) :
    s a (P.fourier 1) = P.fourierConstant (1-a) (1-b) *
      P.lpNorm b (P.dualFourier (P.fourier 1)) := by
  have q := P.full_biprojection m
  rw [P.dualFourier_norm,LinearEquiv.symm_apply_apply,q.fourier_norm ha,q.norm hb,
    P.fourierConstant_large (by linarith) (by linarith),P.full_size,
    ← Real.rpow_add (Complex.pos_iff.mp P.mass_pos).1]
  congr 1
  ring

theorem lower_bound_fails [Nontrivial I] (m : P.weights.Multiplicative) :
    P.lpNorm 0 (P.dualFourier (P.fourier 1)) <
      (P.fourierConstant 0 0)⁻¹ * s 0 (P.fourier 1) := by
  have q := P.full_biprojection m
  rw [P.fourierConstant_free (by norm_num) (by norm_num),inv_one,one_mul,
    P.dualFourier_norm,LinearEquiv.symm_apply_apply,q.norm (by simp),
    q.fourier_norm (by simp),Real.rpow_zero,sub_zero,Real.rpow_one,P.full_size]
  exact P.one_lt_mass

end CatLib.FusionBialgebra
