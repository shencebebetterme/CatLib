/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:40:56 +08:00
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Matrix coefficients on a sphere

In dimension at least two the normalized coefficient of a fixed nonzero
vector fills the complex unit disk on its sphere. Density up to phases
therefore implies density of the absolute coefficients in the unit interval.
-/

@[expose] public section
noncomputable section
namespace CatLib

open scoped InnerProductSpace
open Submodule Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {v : E}

/-- Moving a nonzero vector on its sphere realizes any normalized coefficient
in the closed unit disk. -/
theorem exists_norm_eq_inner_div (hd : 1 < finrank ℂ E) (hv : v ≠ 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ w : E, ‖w‖ = ‖v‖ ∧ ⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ = z := by
  have hdim := (ℂ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv] at hdim
  obtain ⟨u, hu⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℂ (ℂ ∙ v)ᗮ by omega)
  have hu' : ‖(u : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hu (Subtype.ext h))
  have ho : ⟪v, (u : E)⟫_ℂ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
  let t := Real.sqrt (1 - ‖z‖ ^ 2) * ‖v‖ / ‖(u : E)‖
  refine ⟨z • v + (t : ℂ) • (u : E), ?_, ?_⟩
  · have ht : ‖(t : ℂ) • (u : E)‖ = Real.sqrt (1 - ‖z‖ ^ 2) * ‖v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ t by unfold t; positivity)]
      exact div_mul_cancel₀ _ hu'
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (show ⟪z • v, (t : ℂ) • (u : E)⟫_ℂ = 0 by rw [inner_smul_left, inner_smul_right, ho]; ring),
      ht, norm_smul, ← sq, ← sq, mul_pow, mul_pow,
      Real.sq_sqrt (by nlinarith [norm_nonneg z])]
    ring
  · rw [inner_add_right, inner_smul_right, inner_smul_right, ho, mul_zero, add_zero,
      mul_div_cancel_right₀ _ (mt inner_self_eq_zero.mp hv)]

/-- Projective density is sufficient for absolute values. -/
theorem interval_subset_closure_norm_coefficient (hd : 1 < finrank ℂ E) (hv : v ≠ 0)
    {W : Set E} (h : Metric.sphere (0 : E) ‖v‖ ⊆
      closure {w | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ a ∈ W, w = c • a}) :
    Set.Icc (0 : ℝ) 1 ⊆ closure ((fun w => ‖⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ‖) '' W) := by
  rintro t ⟨ht, ht'⟩
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  obtain ⟨w, hw, he⟩ := exists_norm_eq_inner_div hd hv (hnorm.trans_le ht')
  have hw' := h (show w ∈ Metric.sphere (0 : E) ‖v‖ by simpa [Metric.mem_sphere] using hw)
  have hc : Continuous (fun w => ‖⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ‖) :=
    ((continuous_const.inner continuous_id).div_const _).norm
  rw [← hnorm, ← he]
  refine map_mem_closure (f := fun w => ‖⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ‖) hc hw' ?_
  rintro _ ⟨c, hc', a, ha, rfl⟩
  exact ⟨a, ha, by dsimp only; rw [inner_smul_right, mul_div_assoc, norm_mul, hc', one_mul]⟩

/-- A linear isometry sends a given nonzero vector to any point of its sphere. -/
theorem exists_linearIsometry_apply {w : E} (hv : v ≠ 0) (hw : ‖w‖ = ‖v‖) :
    ∃ T : E →ₗᵢ[ℂ] E, T v = w := by
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ E v hv
  let L : (ℂ ∙ v) →ₗᵢ[ℂ] E := {
    toLinearMap := (LinearMap.toSpanSingleton ℂ E w).comp e.symm.toLinearMap
    norm_map' := by
      intro a
      obtain ⟨r, rfl⟩ := e.surjective a
      change ‖e.symm (e r) • w‖ = ‖r • v‖
      rw [e.symm_apply_apply, norm_smul, norm_smul, hw] }
  refine ⟨L.extend, ?_⟩
  change L.extend (⟨v, mem_span_singleton_self v⟩ : ℂ ∙ v) = w
  rw [LinearIsometry.extend_apply, ← LinearEquiv.toSpanNonzeroSingleton_one ℂ E v hv]
  change e.symm (e 1) • w = w
  rw [e.symm_apply_apply, one_smul]

/-- Density of operators modulo phases implies density of vector orbits
modulo phases by continuity of evaluation. -/
theorem sphere_subset_closure_of_projective {I : Type*} (ρ : I → E →ₗ[ℂ] E)
    (hd : ∀ T : E →ₗᵢ[ℂ] E, T.toContinuousLinearMap ∈
      closure {S : E →L[ℂ] E | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ i, ∀ x, S x = c • ρ i x})
    (hv : v ≠ 0) :
    Metric.sphere (0 : E) ‖v‖ ⊆
      closure {w | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ a ∈ Set.range (fun i => ρ i v), w = c • a} := by
  intro w hw
  obtain ⟨T, ht⟩ := exists_linearIsometry_apply hv (show ‖w‖ = ‖v‖ by
    simpa [Metric.mem_sphere] using hw)
  rw [← ht]
  refine map_mem_closure (f := fun S : E →L[ℂ] E => S v) (by fun_prop) (hd T) ?_
  rintro S ⟨c, hc, i, he⟩
  exact ⟨c, hc, ρ i v, ⟨i, rfl⟩, he v⟩

end CatLib
