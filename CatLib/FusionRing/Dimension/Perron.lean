/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Positive eigenvectors and Frobenius–Perron dimension (EGNO §3.2) -/

@[expose] public section

open Matrix
open scoped BigOperators
namespace CatLib

variable {n : Type*} [Fintype n]

/-- A positive vector satisfying the row inequalities supplies an upper bound on the
modulus of every complex eigenvalue. -/
theorem norm_eigenvalue_le_of_row_bound (B : Matrix n n ℝ)
    (hB : ∀ i j, 0 ≤ B i j) {x : n → ℝ} (hx : ∀ i, 0 < x i) {r : ℝ}
    (hr : ∀ i, (B *ᵥ x) i ≤ r * x i) {w : n → ℂ} (hw : w ≠ 0) {μ : ℂ}
    (hμ : B.map Complex.ofReal *ᵥ w = μ • w) : ‖μ‖ ≤ r := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  let : Nonempty n := ⟨j⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun t => ‖w t‖ / x t)
    Finset.univ_nonempty
  let c := ‖w i‖ / x i
  have hc : 0 < c := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hx j)) (hmax j (Finset.mem_univ _))
  have bound (t : n) : ‖w t‖ ≤ c * x t := (div_le_iff₀ (hx t)).mp (hmax t (Finset.mem_univ _))
  have hi : c * x i = ‖w i‖ := div_mul_cancel₀ _ (hx i).ne'
  have row : ∑ t, B i t * x t ≤ r * x i := hr i
  have crow : ∑ t, (B i t : ℂ) * w t = μ * w i := congrFun hμ i
  have estimate : ‖μ‖ * ‖w i‖ ≤ r * ‖w i‖ := calc
    ‖μ‖ * ‖w i‖ = ‖∑ t, (B i t : ℂ) * w t‖ := by rw [crow, norm_mul]
    _ ≤ ∑ t, ‖(B i t : ℂ) * w t‖ := norm_sum_le _ _
    _ ≤ ∑ t, c * (B i t * x t) := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB i t)]
      calc B i t * ‖w t‖ ≤ B i t * (c * x t) := mul_le_mul_of_nonneg_left (bound t) (hB i t)
           _ = c * (B i t * x t) := by ring
    _ ≤ c * (r * x i) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left row hc.le
    _ = r * ‖w i‖ := by rw [← hi]; ring
  exact (le_of_mul_le_mul_right estimate (hi ▸ mul_pos hc (hx i)))

/-- Theorem 3.2.1(3). If a nonnegative matrix `B` has a strictly positive real
eigenvector `x` for `r`, every complex eigenvalue `μ` has modulus at most `r`.
Thus this positive vector detects the largest nonnegative eigenvalue. -/
theorem norm_eigenvalue_le_of_positive_eigenvector (B : Matrix n n ℝ)
    (hB : ∀ i j, 0 ≤ B i j) {x : n → ℝ} (hx : ∀ i, 0 < x i) {r : ℝ}
    (hr : B *ᵥ x = r • x) {w : n → ℂ} (hw : w ≠ 0) {μ : ℂ}
    (hμ : B.map Complex.ofReal *ᵥ w = μ • w) : ‖μ‖ ≤ r :=
  norm_eigenvalue_le_of_row_bound B hB hx (fun i => (congrFun hr i).le) hw hμ

/-- Full form of 3.2.1 for a nonempty finite square matrix `B`. The positive-matrix
clause uses algebraic multiplicity one. `perronFrobenius` in the companion
module `PerronFrobenius` proves all of these assertions. -/
def PerronFrobeniusStatement [DecidableEq n] [Nonempty n] (B : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 ≤ B i j) → ∃ r : ℝ,
    0 ≤ r ∧ (∃ x : n → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ B *ᵥ x = r • x) ∧
    (∀ (μ : ℂ) (w : n → ℂ), w ≠ 0 → B.map Complex.ofReal *ᵥ w = μ • w → ‖μ‖ ≤ r) ∧
    ((∀ i j, 0 < B i j) → 0 < r ∧ B.charpoly.rootMultiplicity r = 1 ∧
      (∃ x : n → ℝ, (∀ i, 0 < x i) ∧ B *ᵥ x = r • x) ∧
      ∀ (μ : ℂ) (w : n → ℂ), μ ≠ (r : ℂ) → w ≠ 0 →
        B.map Complex.ofReal *ᵥ w = μ • w → ‖μ‖ < r) ∧
    ∀ (t : ℝ) (x : n → ℝ), (∀ i, 0 < x i) → B *ᵥ x = t • x → t = r

end CatLib
