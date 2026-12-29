/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import CatLib.LinearAlgebra.DeterminantFour
import Mathlib.Tactic.Ring

/-! # Integral Casimir characteristic polynomials for the rank-four search

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §§5–6 (v2).
-/

@[expose] public section

namespace CatLib.RankFour.Census

open Polynomial

/-- Descending coefficients below the leading term of a monic integral quartic. -/
structure Coefficients where
  cubic : ℤ
  quadratic : ℤ
  linear : ℤ
  constant : ℤ
  deriving DecidableEq, Repr, Hashable

noncomputable def Coefficients.polynomial (q : Coefficients) : ℤ[X] :=
  X^4 + C q.cubic * X^3 + C q.quadratic * X^2 + C q.linear * X + C q.constant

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

def Coefficients.evalInt (q : Coefficients) (x : ℤ) : ℤ :=
  (((x + q.cubic)*x + q.quadratic)*x + q.linear)*x + q.constant

end CatLib.RankFour.Census
