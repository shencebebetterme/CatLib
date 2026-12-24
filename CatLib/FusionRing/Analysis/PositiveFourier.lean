/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:05:01 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierInterpolation
public import CatLib.FusionRing.Analysis.SchurWeights

/-! # Dual Young on the positive inverse Fourier cone

For a nonnegative function the Perron vector attains the operator norm
of its Fourier transform. This gives the precise endpoint needed in
Liu–Palcoux–Wu, Proposition 5.3, for arbitrary weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local irreducible] IsPositiveTrace.schatten
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "d" => P.fusionBasis.dimension
local notation "w" => P.weight
local notation "s" => P.trace_positive.schatten

theorem atom_perron (i : I) : P.atom i * P.perron = (d i : ℂ) • P.perron := by
  rw [← P.atomBasis_apply,P.fusionBasis.dimension_eq]
  exact P.fusionBasis.fpWeights_multiplicative.basis_sum i

theorem fourier_perron (f : I → ℂ) :
    P.fourier f * P.perron = (∑ i, f i * (w i : ℂ) * d i) • P.perron := by
  conv_lhs => rw [expand_points f,map_sum,sum_mul]
  rw [sum_smul]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,P.fourier_point,smul_mul_assoc,smul_mul_assoc,P.atom_perron,smul_smul,smul_smul,
      mul_assoc]

variable [FiniteDimensional ℂ A]

theorem fourier_op_le (f : I → ℂ) :
    s 0 (P.fourier f) ≤ ∑ i, ‖f i‖ * w i * d i := by
  conv_lhs => rw [expand_points f,map_sum]
  apply (P.trace_positive.schatten_sum _ _ (by simp)).trans_eq
  exact sum_congr rfl fun i _ => by
    rw [map_smul,P.fourier_point,P.trace_positive.schatten_smul (by simp),
      P.trace_positive.schatten_smul (by simp),Complex.norm_of_nonneg (P.weight_pos _).le,
      P.atom_op,mul_assoc]

theorem fourier_op_nonneg {f : I → ℂ} (hf : 0 ≤ f) :
    s 0 (P.fourier f) = ∑ i, ‖f i‖ * w i * d i := by
  apply le_antisymm (P.fourier_op_le _)
  have n : P.perron ≠ 0 := fun z => one_ne_zero
    (P.perron_trace.symm.trans (by rw [z,map_zero]))
  have a := P.trace_positive.eigen_le_op n (P.fourier_perron f)
  have e : 0 ≤ ∑ i, f i * (w i : ℂ) * d i :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hf i)
      (Complex.zero_le_real.mpr (P.weight_pos _).le)) (Complex.zero_le_real.mpr (P.dim_pos _).le)
  rw [norm_eq_re e,Complex.re_sum] at a
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) a
  rw [norm_eq_re (hf i),Complex.mul_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.ofReal_re,mul_zero,mul_zero,sub_zero,sub_zero]

theorem dual_nonneg_le {x : A} (h : 0 ≤ P.fourier.symm x) (y : A) :
    s 0 (P.dualConvolution x y) ≤ s 0 x * ‖P.fourier.symm y‖ := by
  have e := P.fourier_op_nonneg h
  rw [LinearEquiv.apply_symm_apply] at e
  rw [e,sum_mul]
  apply (P.fourier_op_le _).trans
  refine sum_le_sum fun i _ => ?_
  rw [Pi.mul_apply,norm_mul,mul_right_comm _ _ (w i),mul_right_comm _ _ (d i)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (P.weight_pos _).le) (P.dim_pos _).le)

theorem dual_nonneg_iff {C : ℝ} (hc : 0 ≤ C) :
    (∀ x y, 0 ≤ P.fourier.symm x →
      s 0 (P.dualConvolution x y) ≤ s 0 x * (C * s 1 y)) ↔ P.transform.Bound C := by
  constructor
  · intro h
    have a : P.transform.inverse.Bound C := by
      intro y
      change P.integral_positive.schatten 0 (P.fourier.symm y) ≤ C * s 1 y
      rw [P.function_norm (by simp),P.lpNorm_infty,pi_norm_le_iff_of_nonneg
        (mul_nonneg hc (P.trace_positive.schatten_nonneg _ _))]
      intro i
      have e := h (P.fourier (point i)) y (by
        rw [LinearEquiv.symm_apply_apply]; exact point_nonneg i)
      rw [dualConvolution,LinearEquiv.symm_apply_apply,mul_comm (point i),point_mul,
        map_smul,P.trace_positive.schatten_smul (by simp),mul_comm] at e
      exact le_of_mul_le_mul_left e (P.trace_positive.schatten_pos 0
        (fun z => (one_ne_zero : (1 : ℂ) ≠ 0) (by
          have k := P.fourier.injective (z.trans (map_zero _).symm)
          exact (point_self i).symm.trans (congrFun k i))))
    exact a.inverse hc
  intro h x y hx
  apply (P.dual_nonneg_le hx y).trans
  apply mul_le_mul_of_nonneg_left _ (P.trace_positive.schatten_nonneg _ _)
  rw [← P.lpNorm_infty,← P.function_norm (by simp)]
  exact h.inverse hc y

theorem dual_nonneg (m : P.weights.Multiplicative) {x : A} (hx : 0 ≤ P.fourier.symm x) (y : A) :
    s 0 (P.dualConvolution x y) ≤ s 0 x * s 1 y := by
  simpa using (P.dual_nonneg_iff zero_le_one).mpr (P.bound_of_multiplicative m) x y hx

end CatLib.FusionBialgebra
