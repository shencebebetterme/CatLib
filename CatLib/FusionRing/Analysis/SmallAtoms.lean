/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:11:26 +08:00
-/
module

public import CatLib.FusionRing.Analysis.UncertaintyConstant
public import CatLib.FusionRing.Analysis.EndpointExamples
public import CatLib.LinearAlgebra.ProjectionTrace

/-! # Small atoms and the necessity of the endpoint factor

For any canonical pair having an atom of mass less than one,
the normalized point at that atom violates both printed uncertainty
principles. A two-point pair attains the corrected lower bounds.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Real Finset WeightedLp
open scoped Classical ComplexOrder
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.size IsPositiveTrace.entropy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

variable [FiniteDimensional ℂ A]
local notation "b" => P.atom
local notation "X" i => P.fourier.symm (b i)

theorem atom_two (i : I) : P.trace_positive.schatten (1/2) (b i) = 1 := by
  apply (sq_eq_sq₀ (P.trace_positive.schatten_nonneg _ _) zero_le_one).mp
  rw [P.trace_positive.schatten_two,P.atom_orthonormal,ite_eq_left rfl,Complex.one_re,one_pow]

omit [FiniteDimensional ℂ A] in
theorem inverse_atom_size (i : I) : P.size (X i) = P.measure i := by
  rw [P.inverse_atom,← P.function_size,P.integral_positive.size_smul (inv_ne_zero (P.weight_ne_zero i)),
    P.function_size,P.size_point]

theorem small_atom_uncertainty {i : I} (h : P.measure i < 1) :
    P.lpNorm (1/2) (X i) = 1 ∧
    P.size (X i) * P.trace_positive.size (b i) < 1 ∧
    P.integral_positive.entropy (X i) + P.trace_positive.entropy (b i) < 0 ∧
    P.trace_positive.entropy (b i) + P.integral_positive.entropy (P.dualFourier (b i)) < 0 := by
  have a := P.atom_two i
  have n : P.lpNorm (1/2) (X i) = 1 := by
    rw [← P.fourier_two,LinearEquiv.apply_symm_apply,a]
  have q := P.trace_positive.size_le_one (b i)
  rw [P.trace_one,Complex.one_re] at q
  have y := (P.trace_positive.entropy_le_log_size a).trans (Real.log_nonpos
    (P.trace_positive.size_nonneg _) q)
  have z : ∀ x, P.lpNorm (1/2) x = 1 → P.size x = P.measure i →
      P.integral_positive.entropy x < 0 := by
    intro x hx sx
    have k := P.integral_positive.entropy_le_log_size
      ((P.function_norm (by norm_num) x).trans hx)
    rw [P.function_size,sx] at k
    exact k.trans_lt (Real.log_neg (P.measure_pos i) h)
  rw [P.inverse_atom_size]
  exact ⟨n,(mul_le_of_le_one_right (P.measure_pos i).le q).trans_lt h,
    add_neg_of_neg_of_nonpos (z _ n (P.inverse_atom_size i)) y,
    add_neg_of_nonpos_of_neg y (z _ ((P.dualFourier_two _).trans a)
      ((P.dualFourier_size _).trans (P.inverse_atom_size i)))⟩

/-- When the minimum allowed mass occurs, it attains the support,
entropy and all interior Hausdorff–Young bounds simultaneously. -/
theorem sharp_atom {i : I} (e : P.endpoint * P.weight i = 1) :
    P.endpoint ^ 2 * P.size (X i) * P.trace_positive.size (b i) = 1 ∧
    P.integral_positive.entropy (X i) + P.trace_positive.entropy (b i) =
      -2 * log P.endpoint ∧
    ∀ a ∈ Set.Ioo (1/2 : ℝ) 1, P.trace_positive.schatten (1-a) (b i) =
      P.endpoint ^ (2*a-1) * P.lpNorm a (X i) := by
  have n : (X i) ≠ 0 := by
    rw [P.inverse_atom]
    exact smul_ne_zero (inv_ne_zero (P.weight_ne_zero _)) (point_ne_zero _)
  have v := P.trace_positive.size_le_one (b i)
  rw [P.trace_one,Complex.one_re] at v
  have h := P.weighted_support n
  rw [LinearEquiv.apply_symm_apply] at h
  have d := le_antisymm (show P.endpoint ^ 2 * P.size (X i) * P.trace_positive.size (b i) ≤ 1 from
    by rw [P.inverse_atom_size,measure,← mul_pow,e,one_pow,one_mul]; exact v) h
  have t (a) (ha : a ∈ Set.Ioo (1/2 : ℝ) 1) := P.weighted_extremizers n ha
  have y : P.endpoint ^ 2 * P.size (X i) * P.trace_positive.size (P.fourier (X i)) = 1 := by
    rwa [LinearEquiv.apply_symm_apply]
  refine ⟨d,?_,fun a ha => ?_⟩
  · have z := ((t (3/4) (by norm_num)).out 2 1).mp y
    have w : P.lpNorm (1/2) (X i) = 1 := by
      rw [← P.fourier_two,LinearEquiv.apply_symm_apply,P.atom_two]
    rw [w] at z
    simpa using z
  · have z := ((t a ha).out 2 4).mp y
    rwa [LinearEquiv.apply_symm_apply] at z

namespace TwoPoint
local notation "P₀" => tiny.bialgebra

theorem tiny_uncertainty :
    (P₀).lpNorm (1/2) ((P₀).fourier.symm ((P₀).atom true)) = 1 ∧
    (P₀).size ((P₀).fourier.symm ((P₀).atom true)) * (P₀).trace_positive.size ((P₀).atom true) < 1 ∧
    (P₀).integral_positive.entropy ((P₀).fourier.symm ((P₀).atom true)) +
      (P₀).trace_positive.entropy ((P₀).atom true) < 0 ∧
    (P₀).trace_positive.entropy ((P₀).atom true) +
      (P₀).integral_positive.entropy ((P₀).dualFourier ((P₀).atom true)) < 0 :=
  (P₀).small_atom_uncertainty (by rw [measure,tiny.bialgebra_weight]; norm_num [tiny])

theorem tiny_endpoint : (P₀).endpoint = 10 := by
  apply le_antisymm
  · apply ((P₀).endpoint_iff _).mp
    apply (P₀).bound_of_atom
    rintro (_|_)
    · change (P₀).trace_positive.schatten 0 ((P₀).atom (P₀).unit) ≤ 10 * (P₀).weight (P₀).unit
      rw [(P₀).atom_unit,(P₀).weight_unit,
        (P₀).trace_positive.schatten_partial (by simp) one_ne_zero (by simp)]
      norm_num
    · rw [tiny.bialgebra_atom,show (basis false).basis true = table false true from rfl,
        sign_norm tiny (a := 0) (by simp),tiny.bialgebra_weight]
      norm_num [tiny]
  have h := ((P₀).fusionBasis.dimension_ge_one true).trans ((P₀).dimension_le_endpoint true)
  rw [tiny.bialgebra_weight,show tiny.value true = 1/10 from rfl] at h
  linarith

theorem tiny_sharp :
    (P₀).integral_positive.entropy ((P₀).fourier.symm ((P₀).atom true)) +
      (P₀).trace_positive.entropy ((P₀).atom true) = -2 * log 10 ∧
    ∀ a ∈ Set.Ioo (1/2 : ℝ) 1, (P₀).trace_positive.schatten (1-a) ((P₀).atom true) =
      (10:ℝ) ^ (2*a-1) * (P₀).lpNorm a ((P₀).fourier.symm ((P₀).atom true)) := by
  have e : (P₀).endpoint * (P₀).weight true = 1 := by
    rw [tiny_endpoint,tiny.bialgebra_weight]; norm_num [tiny]
  simpa only [tiny_endpoint] using ((P₀).sharp_atom e).2

end TwoPoint

end CatLib.FusionBialgebra
