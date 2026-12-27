/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:12:01 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A determinant-normalized trace obstruction to finite projective order
-/

@[expose] public section
noncomputable section
namespace Matrix
open Module

/-- Conjugates of the trace of a periodic operator have absolute value at most the dimension. -/
theorem _root_.LinearMap.norm_conjugate_trace_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) {m : ℕ} (hm : 0 < m)
    (h : T ^ m = 1) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ‖σ (LinearMap.trace ℂ V T)‖ ≤ finrank ℂ V := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have ht := Module.End.trace_pow_eq_sum_of_pow_eq_one hm hζ h
  have hzero := ht 0
  have hone := ht 1
  simp only [pow_zero, LinearMap.trace_one, Nat.mul_zero, mul_one, ← Nat.cast_sum] at hzero
  have hdim : (finrank ℂ V : ℝ) =
      ∑ i ∈ Finset.range m, (finrank ℂ (T.eigenspace (ζ ^ i)) : ℝ) := by exact_mod_cast hzero
  have hn : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.pow_eq_one, map_one]) hm.ne'
  rw [pow_one] at hone
  rw [hone, map_sum, hdim]
  exact (norm_sum_le _ _).trans (by simp [norm_pow, hn])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A scalar power bounds every conjugate of the scale-independent quantity
`tr(M)^d / det(M)` by `d^d`. The proof removes the scalar before taking the spectrum. -/
theorem norm_trace_pow_le_of_scalar_pow (M : Matrix ι ι ℂ)
    (hdet : M.det ≠ 0) {m : ℕ} (hm : 0 < m) {s : ℂ} (hM : M ^ m = s • (1 : Matrix ι ι ℂ))
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ‖σ M.trace‖ ^ Fintype.card ι ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι * ‖σ M.det‖ := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · have e : M = 1 := by ext i; exact isEmptyElim i
    simp [e]
  have hs : s ≠ 0 := by
    rintro rfl
    apply pow_ne_zero m hdet
    rw [← det_pow, hM, zero_smul, det_zero]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq s hm
  have hn : z ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hz; exact hs hz.symm
  let T := z⁻¹ • M
  have ht : T ^ m = 1 := by
    unfold T
    rw [smul_pow, inv_pow, hz, hM, smul_smul, inv_mul_cancel₀ hs,
      one_smul]
  have hd : ‖σ T.det‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ← det_pow, ht, det_one, map_one]) hm.ne'
  have htr : ‖σ T.trace‖ ≤ Fintype.card ι := by
    have h := LinearMap.norm_conjugate_trace_le T.toLin' hm
      (by rw [← Matrix.toLin'_pow, ht, Matrix.toLin'_one]; rfl) σ
    simpa [Matrix.trace_toLin'_eq] using h
  have e : M = z • T := by simp [T, smul_smul, hn]
  rw [e, trace_smul, smul_eq_mul, det_smul, map_mul, map_mul, map_pow, norm_mul, norm_mul,
    norm_pow, hd, mul_one, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htr _) (by positivity)

/-- Cross multiplication avoids division in explicit two-dimensional models. -/
theorem norm_ratio_le_of_scalar_pow (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det ≠ 0) {z : ℂ} (hz : M.trace ^ 2 = M.det * z)
    {m : ℕ} (hm : 0 < m) {s : ℂ} (hM : M ^ m = s • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (σ : ℂ ≃ₐ[ℚ] ℂ) : ‖σ z‖ ≤ 4 := by
  have h := M.norm_trace_pow_le_of_scalar_pow hdet hm hM σ
  rw [Fintype.card_fin, ← norm_pow, ← map_pow, hz, map_mul, norm_mul, mul_comm] at h
  have hn : 0 < ‖σ M.det‖ := norm_pos_iff.mpr (by simpa using hdet)
  norm_num at h
  exact le_of_mul_le_mul_right h hn

end Matrix
