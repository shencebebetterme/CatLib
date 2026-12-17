/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:47:49 +08:00
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! # Finite power moments

Weighted eigenvalues determine a sequence of moments. Polynomial relations
on their support give recurrences. Interpolation recovers every weight on
distinct nodes. The associated Hankel determinant gives the discriminant
times the product of the weights.
-/

@[expose] public section
namespace CatLib
open Polynomial Matrix
variable {R I : Type*} [CommRing R] [Fintype I]

/-- The m-th power moment of a finite family of weighted values. -/
def powerMoment (x w : I → R) (m : ℕ) : R := ∑ i, w i * x i^m

/-- Multiplying a polynomial by X^m before taking its weighted sum gives
the shifted linear combination of its coefficient moments. -/
theorem powerMoment_polynomial (x w : I → R) (P : R[X]) (m : ℕ) :
    ∑ k ∈ P.support, P.coeff k * powerMoment x w (m+k) =
      ∑ i, (w i * x i^m) * P.eval (x i) := by
  simp only [powerMoment,Finset.mul_sum,pow_add,Polynomial.eval_eq_sum,Polynomial.sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Every polynomial vanishing on the support gives an all-orders recurrence. -/
theorem powerMoment_recurrence (x w : I → R) (P : R[X]) (roots : ∀ i, P.eval (x i) = 0) (m : ℕ) :
    ∑ k ∈ P.support, P.coeff k * powerMoment x w (m+k) = 0 := by
  simp [powerMoment_polynomial,roots]

/-- Recover a weight from the moments using the Lagrange polynomial of its node. -/
theorem powerMoment_recover {K : Type*} [Field K] [DecidableEq I] (x w : I → K)
    (distinct : Function.Injective x) (i : I) :
    let P := Lagrange.basis Finset.univ x i
    ∑ k ∈ P.support, P.coeff k * powerMoment x w k = w i := by
  intro P
  have eval (j : I) : P.eval (x j) = if j = i then 1 else 0 := by
    by_cases eq : j = i
    · subst j; simpa using Lagrange.eval_basis_self distinct.injOn (Finset.mem_univ i)
    · simpa [eq] using Lagrange.eval_basis_of_ne (Ne.symm eq) (Finset.mem_univ j)
  simpa [eval] using powerMoment_polynomial x w P 0

/-- The Hankel matrix of the first 2n−1 moments factors through the Vandermonde matrix. -/
theorem powerMoment_matrix {n : ℕ} (x w : Fin n → R) :
    Matrix.of (fun i j : Fin n => powerMoment x w (i.val+j.val)) =
      (vandermonde x)ᵀ * diagonal w * vandermonde x := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,powerMoment,pow_add,Matrix.mul_diagonal,
    Matrix.transpose_apply,Matrix.vandermonde_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The determinant of the moment matrix counts repeated nodes by vanishing
and scales by the product of their weights. -/
theorem det_powerMoment_matrix {n : ℕ} (x w : Fin n → R) :
    (Matrix.of (fun i j : Fin n => powerMoment x w (i.val+j.val))).det =
      (vandermonde x).det^2 * ∏ i,w i := by
  rw [powerMoment_matrix,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  ring

/-- Nonnegative real weights give a positive semidefinite moment matrix. -/
theorem posSemidef_powerMoment_matrix {n : ℕ} (x w : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i) :
    (Matrix.of (fun i j : Fin n => powerMoment x w (i.val+j.val))).PosSemidef := by
  rw [powerMoment_matrix]
  simpa using (Matrix.posSemidef_diagonal_iff.mpr nonneg).conjTranspose_mul_mul_same (vandermonde x)

end CatLib
