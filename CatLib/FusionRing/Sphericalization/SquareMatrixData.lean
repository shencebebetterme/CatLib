/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:37:01 +08:00
-/
module

public import CatLib.FusionRing.Sphericalization.FactorSearch
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Finset.Sort

/-! # Computing the signed square matrix polynomial

Its coefficients are signed sums of principal minors. Each minor is
computed in the natural ordering of the selected subset of simple labels.
-/

@[expose] public section
namespace CatLib.IntrinsicSphericalization

/-- The integer matrix formed by summing the squares of the signed
multiplication matrices. This construction uses only the input tensor. -/
def signedSquareMatrix {r : ℕ} (T : Fin r → Fin r → Fin r → ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  ∑ i,Matrix.of (T i)*Matrix.of (T i)

end CatLib.IntrinsicSphericalization

namespace CatLib.SignedTensorSearch
open Matrix Polynomial IntrinsicSphericalization

def minorDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), (-1 : ℤ)^(j:ℕ) * A 0 j * minorDet n (A.submatrix Fin.succ j.succAbove)

private theorem minorDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : minorDet n A = A.det := by
  induction n with
  | zero => exact Matrix.det_fin_zero.symm
  | succ n ih => simp only [minorDet,Matrix.det_succ_row_zero,ih]

def principalMinor {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (s : Finset (Fin r)) : ℤ :=
  let e := s.orderIsoOfFin rfl
  minorDet s.card (A.submatrix (fun j => (e j : Fin r)) (fun j => (e j : Fin r)))

private theorem principalMinor_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (s : Finset (Fin r)) :
    principalMinor A s = (A.submatrix (Subtype.val : s → Fin r) Subtype.val).det := by
  let e := (s.orderIsoOfFin rfl).toEquiv
  rw [principalMinor, minorDet_eq]
  exact Matrix.det_submatrix_equiv_self e (A.submatrix (Subtype.val : s → Fin r) Subtype.val)

def matrixCoefficient {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i : ℕ) : ℤ :=
  (-1 : ℤ)^(r-i) * ∑ s ∈ Finset.univ.powersetCard (r-i), principalMinor A s

private theorem matrixCoefficient_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i : ℕ) (hi : i≤r) :
    matrixCoefficient A i = A.charpoly.coeff i := by
  simpa only [Fintype.card_fin, Nat.sub_sub_self hi, matrixCoefficient,principalMinor_eq] using
    (A.charpoly_coeff_eq_sum_minors (r-i) (by simp)).symm

/-- The lower coefficients of the rank-degree characteristic polynomial,
in ascending order. This function is executable on an integer tensor. -/
def squareMatrixData {r : ℕ} (T : Tensor r) : MonicData :=
  ⟨List.ofFn (fun i : Fin r => matrixCoefficient (signedSquareMatrix T) i)⟩

private theorem coefficient_ofFn {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    MonicData.coefficient (List.ofFn f) i = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun j => f j.succ) j

/-- The computed coefficient list represents precisely the polynomial
used in the intrinsic global-dimension theorem. -/
theorem squareMatrixData_polynomial {r : ℕ} (T : Tensor r) :
    (squareMatrixData T).polynomial = (signedSquareMatrix T).charpoly := by
  let A := signedSquareMatrix T
  have deg : (squareMatrixData T).polynomial.natDegree = r := by simp [squareMatrixData,MonicData.degree]
  have degreeA : A.charpoly.natDegree = r := by simp [A]
  ext i
  rcases lt_trichotomy i r with h | rfl | h
  · rw [MonicData.coeff_polynomial]
    exact (coefficient_ofFn (fun j : Fin r => matrixCoefficient (signedSquareMatrix T) j) ⟨i,h⟩).trans
      (matrixCoefficient_eq A i h.le)
  · calc
      (squareMatrixData T).polynomial.coeff i = (1 : ℤ) := by simpa only [deg] using (squareMatrixData T).monic.coeff_natDegree
      _ = A.charpoly.coeff i := by simpa only [degreeA] using A.charpoly_monic.coeff_natDegree.symm
  · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt h),
      coeff_eq_zero_of_natDegree_lt (degreeA.trans_lt h)]

end CatLib.SignedTensorSearch
