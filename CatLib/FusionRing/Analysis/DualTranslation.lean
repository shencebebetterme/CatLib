/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:50:36 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceRange
public import CatLib.FusionRing.Analysis.DualSupport
public import CatLib.FusionRing.Analysis.SchurBishift

/-! # Dual translation and equality in the sum-set bound

The normalized convolution by a nonzero projection is a unital
trace-preserving positive map. For a projection its image is a
projection exactly when every active Fourier coefficient is multiplied
by a unit complex number.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {p q : A}
local notation "t" => P.trace
local notation "F" => P.fourier.symm
local notation "D" => P.dualConvolution
local notation "S" => P.trace_positive.size

def dualTranslate (P : FusionBialgebra I A) (p q : A) :=
  (P.trace q)⁻¹ • P.dualConvolution p q

def saturatedAtoms (P : FusionBialgebra I A) (q : A) :=
  {i | ‖P.fourier.symm q i‖ = (P.trace q).re}

theorem projection_trace (P : FusionBialgebra I A) (hq : IsStarProjection q) :
    ((P.trace q).re : ℂ) = P.trace q := by
  refine Complex.ext rfl ?_
  have h := P.trace_positive.2.1 q
  rw [show star q = _ from hq.isSelfAdjoint,Complex.star_def] at h
  have v := congrArg Complex.im h
  rw [Complex.conj_im] at v
  rw [Complex.ofReal_im]
  linarith

theorem dualTranslate_trace (P : FusionBialgebra I A) (hq : IsStarProjection q) (nq : q ≠ 0)
    (p : A) : P.trace (P.dualTranslate p q) = P.trace p := by
  have a := (P.trace_positive.positive_projection hq nq).ne'
  rw [dualTranslate,map_smul,P.trace_dualConvolution,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ a,
    mul_one]

theorem inverse_dualTranslate (P : FusionBialgebra I A) (p q : A) :
    P.fourier.symm (P.dualTranslate p q) =
      (P.trace q)⁻¹ • (P.fourier.symm p * P.fourier.symm q) := by
  rw [dualTranslate,map_smul,dualConvolution,LinearEquiv.symm_apply_apply]

theorem dualTranslate_compl (P : FusionBialgebra I A) (hq : IsStarProjection q) (nq : q ≠ 0)
    (p : A) : P.dualTranslate (1-p) q = 1 - P.dualTranslate p q := by
  have a := (P.trace_positive.positive_projection hq nq).ne'
  have e : P.dualConvolution (1-p) q = P.dualConvolution 1 q - P.dualConvolution p q := by
    simp only [dualConvolution,map_sub,sub_mul]
  rw [dualTranslate,e,P.dualConvolution_comm 1,P.dualConvolution_one,smul_sub,
    inv_smul_smul₀ a,dualTranslate]

theorem translate_norm_eq (P : FusionBialgebra I A) (hq : IsStarProjection q) (nq : q ≠ 0) (p : A) (i : I) :
    ‖P.fourier.symm (P.dualTranslate p q) i‖ =
      ‖P.fourier.symm p i‖ * (‖P.fourier.symm q i‖ / (P.trace q).re) := by
  rw [P.inverse_dualTranslate,Pi.smul_apply,Pi.mul_apply,norm_smul,norm_mul,norm_inv,
    norm_eq_re (P.trace_positive.positive_projection hq nq).le]
  ring

variable [FiniteDimensional ℂ A]

theorem inverse_square (P : FusionBialgebra I A) (x : A) :
    (P.trace (star x*x)).re = ∑ i, P.measure i * ‖P.fourier.symm x i‖^2 := by
  rw [← P.trace_positive.schatten_two]
  conv_lhs => rw [← P.fourier.apply_symm_apply x,P.fourier_two,lpNorm,
    WeightedLp.lp_two_sq P.measure_pos]

namespace DualSchur
variable (h : P.DualSchur)
include h

theorem projection_bound (hq : IsStarProjection q) (i : I) :
    ‖F q i‖ ≤ (t q).re := by
  have a : P.integral_positive.schatten 0 (F q) ≤
      1 * P.trace_positive.schatten 1 q := h.bound.inverse zero_le_one q
  rw [P.function_norm (by simp),P.lpNorm_infty,P.trace_positive.schatten_one_projection hq,
    one_mul] at a
  exact (norm_le_pi_norm _ _).trans a

variable (hp : IsStarProjection p) (hq : IsStarProjection q) (nq : q ≠ 0)
include hp hq nq

omit [FiniteDimensional ℂ A] in
theorem translate_positive : IsStarSquare (P.dualTranslate p q) :=
  (h.positive (.projection hp) (.projection hq)).smul
    (inv_nonneg.mpr (P.trace_positive.positive_projection hq nq).le)

omit [FiniteDimensional ℂ A] in
theorem translate_complement : IsStarSquare (1 - P.dualTranslate p q) := by
  rw [← P.dualTranslate_compl hq nq]
  exact h.translate_positive hp.one_sub hq nq

theorem sum_set_eq_iff :
    S (D p q) = S p ↔ IsStarProjection (P.dualTranslate p q) := by
  rw [P.trace_positive.projection_iff_size (h.translate_complement hp hq nq),
    P.dualTranslate_trace hq nq,dualTranslate,P.trace_positive.size_smul
      (inv_ne_zero (P.trace_positive.positive_projection hq nq).ne'),
    P.trace_positive.size_projection hp]

theorem translate_projection_iff :
    IsStarProjection (P.dualTranslate p q) ↔ Function.support (F p) ⊆ P.saturatedAtoms q := by
  rw [P.trace_positive.projection_iff_square (h.translate_positive hp hq nq)
    (h.translate_complement hp hq nq),P.dualTranslate_trace hq nq]
  have e : (t p).re = ∑ i, P.measure i * ‖F p i‖^2 := by
    simpa only [show star p = _ from hp.isSelfAdjoint,hp.isIdempotentElem.eq]
      using P.inverse_square p
  rw [e,P.inverse_square]
  have pos := (Complex.pos_iff.mp (P.trace_positive.positive_projection hq nq)).1
  have le (i : I) (_ : i ∈ univ) :
      P.measure i * ‖F (P.dualTranslate p q) i‖^2 ≤ P.measure i * ‖F p i‖^2 := by
    apply mul_le_mul_of_nonneg_left _ (P.measure_pos i).le
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [P.translate_norm_eq hq nq]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one pos).mpr (h.projection_bound hq i))
  rw [sum_eq_sum_iff_of_le le]
  constructor
  · intro he i hi
    have a := mul_left_cancel₀ (P.measure_pos i).ne' (he i (mem_univ i))
    have b := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a
    rw [P.translate_norm_eq hq nq] at b
    exact (div_eq_one_iff_eq pos.ne').mp ((mul_eq_left₀ (norm_ne_zero_iff.mpr hi)).mp b)
  intro he i _
  rw [P.translate_norm_eq hq nq]
  by_cases n : F p i = 0
  · simp [n]
  rw [show ‖F q i‖ = (t q).re from he n,div_self pos.ne',mul_one]

end DualSchur
end CatLib.FusionBialgebra
