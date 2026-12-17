/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.Arithmetic
public import CatLib.FusionRing.RankThree.NormalForms
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination

/-! # The rank-three Casimir matrix

The characteristic determinant in §2.1 of
<https://hexagonmath.org/2611.00642v1> yields the two numerical coefficients
used in the moment tests.
-/

@[expose] public section

namespace CatLib.RankThree.Parameters

/-- Left multiplication by X, with the input indexing columns. -/
def leftX (p : Parameters) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; 1, p.m, p.k; 0, p.k, p.l]

/-- Left multiplication by Y in the same basis. -/
def leftY (p : Parameters) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 1; 0, p.k, p.l; 1, p.l, p.n]

/-- The entries of both matrices are the structure constants of the table. -/
theorem multiplication_matrices (p : Parameters) (i j : Fin 3) :
    p.leftX i j = selfDualTable p.k p.l p.m p.n 1 j i ∧
    p.leftY i j = selfDualTable p.k p.l p.m p.n 2 j i := by
  fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl⟩

/-- Left multiplication by Ω = 3 + (l+m) X + (k+n) Y. -/
def casimirMatrix (p : Parameters) : Matrix (Fin 3) (Fin 3) ℤ :=
  (3:ℤ) • 1 + ((p.l : ℤ)+p.m) • p.leftX + ((p.k : ℤ)+p.n) • p.leftY

set_option maxRecDepth 4096 in
/-- Equation (2.4) evaluated at any integer. In particular the codegree
determinant is c and the quadratic coefficient is minus b. -/
theorem characteristic_det (p : Parameters) (t : ℤ) :
    (t • 1 - p.casimirMatrix).det = t^3 - p.b*t^2 + p.c*t - p.c := by
  let k : ℤ := p.k
  let l : ℤ := p.l
  let m : ℤ := p.m
  let n : ℤ := p.n
  have ha : k^2 + l^2 = k*n + l*m + 1 := by
    dsimp [k,l,m,n]
    exact_mod_cast p.assoc
  simp only [Matrix.det_fin_three, casimirMatrix, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, b, c]
  norm_num [leftX, leftY, zsmul_eq_mul]
  simp only [show (p.k : ℤ) = k from rfl, show (p.l : ℤ) = l from rfl,
    show (p.m : ℤ) = m from rfl, show (p.n : ℤ) = n from rfl]
  linear_combination (-4*k^2*t + 5*k^2 - 3*k*n*t + 5*k*n + l^2 + l*m*t +
    l*m - m^2*t + 2*m^2 - n^2*t + 2*n^2 + 2*t^2 - 7*t + 7) * ha

open Polynomial

/-- The integral cubic having the formal codegrees as its roots. -/
noncomputable def codegreePolynomial (p : Parameters) : Polynomial ℤ :=
  X^3 - C p.b * X^2 + C p.c * X - C p.c

theorem casimir_charpoly (p : Parameters) : p.casimirMatrix.charpoly = p.codegreePolynomial := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly]
  change (Matrix.diagonal (fun _ => t) - p.casimirMatrix).det = _
  simpa [Matrix.smul_one_eq_diagonal, codegreePolynomial] using p.characteristic_det t

/-- Cubicity as used in Section 4 is irreducibility over ℚ. -/
def IsCubic (p : Parameters) : Prop := Irreducible (p.codegreePolynomial.map (Int.castRingHom ℚ))

theorem not_cubic_of_zero_l (p : Parameters) (hl : p.l = 0) : ¬p.IsCubic := by
  obtain ⟨hk, hn⟩ := p.near_group hl
  have hd : (p.codegreePolynomial.map (Int.castRingHom ℚ)).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), ← p.casimir_charpoly]
    simp
  intro hc
  apply hc.not_isRoot_of_natDegree_ne_one (by omega) (x := (2 : ℚ))
  simp [Polynomial.IsRoot, codegreePolynomial, c, b, hk, hl, hn]
  ring

end CatLib.RankThree.Parameters
