/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:10:08 +08:00
-/
module

public import CatLib.FusionRing.Analysis.EntropyUncertainty
public import CatLib.LinearAlgebra.ScaledFourier

/-! # The Fourier constant for arbitrary canonical weights

Liu–Palcoux–Wu, §§4 and 6. The largest ratio of the intrinsic
dimension to the corresponding weight governs both uncertainty
bounds. This ratio is at least one and is attained on an atom.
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

def endpoint : ℝ :=
  univ.sup' ⟨P.unit,mem_univ _⟩ fun i => P.fusionBasis.dimension i / P.weight i

theorem endpoint_le_iff (c : ℝ) :
    P.endpoint ≤ c ↔ ∀ i, P.fusionBasis.dimension i ≤ c * P.weight i := by
  simp only [endpoint,sup'_le_iff,mem_univ,forall_const,div_le_iff₀ (P.weight_pos _)]

theorem dimension_le_endpoint (i : I) :
    P.fusionBasis.dimension i ≤ P.endpoint * P.weight i :=
  (P.endpoint_le_iff _).mp le_rfl _

theorem endpoint_ge_one : 1 ≤ P.endpoint := by
  simpa only [P.weight_unit,mul_one] using
    (P.fusionBasis.dimension_ge_one P.unit).trans (P.dimension_le_endpoint P.unit)

theorem endpoint_pos : 0 < P.endpoint := zero_lt_one.trans_le P.endpoint_ge_one

theorem endpoint_eq_one (m : P.weights.Multiplicative) : P.endpoint = 1 := by
  apply le_antisymm _ P.endpoint_ge_one
  rw [P.endpoint_le_iff]
  exact fun i => by rw [one_mul,(P.multiplicative_iff_norm.mp m) i]

variable [FiniteDimensional ℂ A]
local notation "K" => P.endpoint
local notation "s" => P.trace_positive.schatten

theorem endpoint_iff (c : ℝ) : P.transform.Bound c ↔ K ≤ c := by
  rw [P.fourier_bound_iff,P.endpoint_le_iff]

theorem endpoint_bound : P.transform.Bound K := (P.endpoint_iff _).mpr le_rfl

theorem endpoint_attained : ∃ i, s 0 (P.fourier (point i)) = K * P.lpNorm 1 (point i) := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' ⟨P.unit,mem_univ _⟩
    (fun i => P.fusionBasis.dimension i / P.weight i)
  refine ⟨i,?_⟩
  rw [P.fourier_point,P.trace_positive.schatten_smul (by simp),P.atom_op,
    Complex.norm_of_nonneg (P.weight_pos _).le,P.lpNorm_point,measure,endpoint,hi]
  have n := (P.weight_pos i).ne'
  field_simp

theorem weighted_entropy (x : I → ℂ) :
    -4 * P.lpNorm (1/2) x ^ 2 * log (P.lpNorm (1/2) x) -
      2 * P.lpNorm (1/2) x ^ 2 * log K ≤
    P.integral_positive.entropy x + P.trace_positive.entropy (P.fourier x) := by
  rw [← P.function_norm (by norm_num)]
  exact P.endpoint_bound.hirschman_beckner P.endpoint_pos x

theorem weighted_dual_entropy (x : A) :
    -4 * s (1/2) x ^ 2 * log (s (1/2) x) - 2 * s (1/2) x ^ 2 * log K ≤
    P.trace_positive.entropy x + P.integral_positive.entropy (P.dualFourier x) :=
  (P.dual_bound P.endpoint_pos.le P.endpoint_bound).hirschman_beckner P.endpoint_pos x

theorem weighted_support {x : I → ℂ} (n : x ≠ 0) :
    1 ≤ K ^ 2 * P.size x * P.trace_positive.size (P.fourier x) :=
  P.donoho_stark_bound P.endpoint_pos.le P.endpoint_bound n

/-- Equality at any fixed interior Hausdorff–Young exponent is equivalent
to equality in both scaled uncertainty inequalities. -/
theorem weighted_extremizers {x : I → ℂ} (n : x ≠ 0) {a : ℝ}
    (ha : a ∈ Set.Ioo (1/2 : ℝ) 1) :
    List.TFAE [
      P.integral_positive.entropy x + P.trace_positive.entropy (P.fourier x) =
        -4 * P.lpNorm (1/2) x ^ 2 * log (P.lpNorm (1/2) x) -
          2 * P.lpNorm (1/2) x ^ 2 * log K,
      K ^ 2 * P.size x * P.trace_positive.size (P.fourier x) = 1,
      MultipleOfPartial x ∧ MultipleOfPartial (P.fourier x) ∧
        s 0 (P.fourier x) = K * P.lpNorm 1 x ∧ ‖x‖ = K * s 1 (P.fourier x),
      s (1-a) (P.fourier x) = K ^ (2*a-1) * P.lpNorm a x] := by
  tfae_have 1 ↔ 2 := by
    rw [← P.function_norm (by norm_num),← P.function_size]
    exact P.endpoint_bound.entropy_iff P.endpoint_pos n
  tfae_have 3 ↔ 2 := by
    rw [← P.lpNorm_infty,← P.function_norm (by simp),← P.function_norm (by simp),
      ← P.function_size]
    exact P.endpoint_bound.extremal_iff P.endpoint_pos n
  tfae_have 4 ↔ 2 := by
    rw [← P.function_norm (show a ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [ha.1],ha.2.le⟩),
      ← P.function_size]
    exact P.endpoint_bound.hausdorff_young_iff P.endpoint_pos n ha
  tfae_finish

end CatLib.FusionBialgebra
