/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Data
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Integral Casimir characteristic polynomials for the rank-four search -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour Polynomial

/-- Descending coefficients below the leading term of a monic integral quartic. -/
structure Coefficients where
  cubic : ℤ
  quadratic : ℤ
  linear : ℤ
  constant : ℤ
  deriving DecidableEq, Repr, Hashable

noncomputable def Coefficients.polynomial (q : Coefficients) : ℤ[X] :=
  X^4 + C q.cubic * X^3 + C q.quadratic * X^2 + C q.linear * X + C q.constant

section Determinants

variable {R : Type*} [CommRing R]

def minor2 (A : Matrix (Fin 4) (Fin 4) R) (i j k l : Fin 4) : R :=
  A i k * A j l - A i l * A j k

def minor3 (A : Matrix (Fin 4) (Fin 4) R) (i j k a b c : Fin 4) : R :=
  A i a * minor2 A j k b c - A i b * minor2 A j k a c + A i c * minor2 A j k a b

def det4 (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 0 * minor3 A 1 2 3 1 2 3 - A 0 1 * minor3 A 1 2 3 0 2 3 +
  A 0 2 * minor3 A 1 2 3 0 1 3 - A 0 3 * minor3 A 1 2 3 0 1 2

theorem det4_eq_det (A : Matrix (Fin 4) (Fin 4) R) : det4 A = A.det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    det4, minor3, minor2, Fin.succAbove]
  ring

end Determinants

/-- Compute the coefficients by principal minors. No polynomial factoring or
real-root approximation is needed to form the census keys. -/
def coefficients (A : Matrix (Fin 4) (Fin 4) ℤ) : Coefficients :=
  ⟨-(A 0 0 + A 1 1 + A 2 2 + A 3 3),
   minor2 A 0 1 0 1 + minor2 A 0 2 0 2 + minor2 A 0 3 0 3 +
     minor2 A 1 2 1 2 + minor2 A 1 3 1 3 + minor2 A 2 3 2 3,
   -(minor3 A 0 1 2 0 1 2 + minor3 A 0 1 3 0 1 3 +
     minor3 A 0 2 3 0 2 3 + minor3 A 1 2 3 1 2 3),
   det4 A⟩

theorem coefficients_polynomial (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (coefficients A).polynomial = A.charpoly := by
  rw [Matrix.charpoly, ← det4_eq_det]
  simp [Coefficients.polynomial, coefficients, det4, minor3, minor2,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  ring

end Papers.Rank4
