/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Expansion of a four-by-four determinant by minors

This executable formula is shared by multiplicity table and weighted
moment computations in rank four. Adapted from the CatLib formalization
of Dong–Palcoux–Plessis, *Grothendieck rings of complex fusion categories: rank 4*.
-/

@[expose] public section
namespace CatLib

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

end CatLib
