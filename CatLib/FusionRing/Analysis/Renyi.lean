/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:27:35 +08:00
-/
module

public import CatLib.FusionRing.Analysis.BiprojectionNorm
public import CatLib.LinearAlgebra.TraceEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Rényi uncertainty

Liu–Palcoux–Wu, Theorem 4.11. This is the usual logarithmic Rényi
entropy. At reciprocal exponent `1/2` its coefficient vanishes.
With the printed definition (omitting the logarithm), even
`t = s = 1` fails on the normalized constant function of every
nontrivial standard fusion bialgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open WeightedLp Real
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 550000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A) [FiniteDimensional ℂ A] {a b : ℝ}
local notation "μ" => Complex.re (P.integral 1)
local notation "s" => P.trace_positive.schatten

theorem log_uncertainty (h : P.transform.Bound 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {x : I → ℂ} (n : x ≠ 0) :
    -log (P.fourierConstant a b) ≤ log (s a (P.fourier x)) - log (P.lpNorm b x) := by
  have k := P.dualFourier_upper h ha hb (P.fourier x)
  rw [P.dualFourier_norm,LinearEquiv.symm_apply_apply] at k
  have u := Real.log_le_log (lp_pos P.measure_pos b n) k
  rw [Real.log_mul (P.fourierConstant_pos _ _).ne'
    (P.trace_positive.schatten_pos _ ((map_ne_zero_iff _ P.fourier.injective).mpr n)).ne'] at u
  rw [lpNorm]
  linarith

theorem renyi_uncertainty (h : P.transform.Bound 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {x : I → ℂ} (nx : P.lpNorm (1/2) x = 1) :
    -log (P.fourierConstant a b) ≤
      (a-1/2) * P.trace_positive.renyi a (P.fourier x) + (1/2-b) * P.integral_positive.renyi b x := by
  have k := (P.function_norm (a := 1/2) (by norm_num) x).trans nx
  have n : x ≠ 0 := fun e => zero_ne_one
    ((P.integral_positive.schatten_zero (a := 1/2) (by norm_num)).symm.trans (e ▸ k))
  rw [show 1/2-b = -(b-1/2) by ring,neg_mul,← sub_eq_add_neg,
    P.integral_positive.renyi_weighted b k,
    P.trace_positive.renyi_weighted a ((P.fourier_two x).trans nx),P.function_norm hb]
  exact P.log_uncertainty h ha hb n

/-- At order one half, the non-logarithmic formula applied to
`|x|²` is the square of the trace norm of `x`. -/
theorem printed_renyi_fails [Nontrivial I] (m : P.weights.Multiplicative) :
    ∃ x : I → ℂ, P.lpNorm (1/2) x = 1 ∧
      (1-1/2) * (s 1 (P.fourier x))^2 + (1/2-1) * (P.lpNorm 1 x)^2 <
        -log (P.fourierConstant 1 1) := by
  have p := P.one_lt_mass
  have u := zero_lt_one.trans p
  have q := P.full_biprojection m
  let c := ((√μ)⁻¹ : ℝ)
  have z : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))
  have w : c^2 = μ⁻¹ := by unfold c; rw [inv_pow,sq_sqrt u.le]
  refine ⟨(c:ℂ) • (1 : I → ℂ),?_,?_⟩
  · rw [← P.function_norm (by norm_num),P.integral_positive.schatten_smul (by norm_num),
      z,P.function_norm (by norm_num),q.norm (by norm_num),P.full_size,← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr u).ne'
  have r := self_lt_sinh_iff.mpr (Real.log_pos p)
  rw [sinh_eq,exp_neg,exp_log u] at r
  rw [map_smul,P.trace_positive.schatten_smul (by simp),z,q.fourier_norm (by simp),sub_self,
    Real.rpow_zero,mul_one,w,← P.function_norm (by simp),P.integral_positive.schatten_smul
      (by simp),z,P.function_norm (by simp),q.norm (by simp),P.full_size,Real.rpow_one,
    mul_pow,w,sq,inv_mul_cancel_left₀ u.ne' μ,
    P.fourierConstant_large (by norm_num) (by norm_num),add_sub_cancel_right,Real.rpow_one]
  linarith

end CatLib.FusionBialgebra
