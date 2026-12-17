/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.OrderOfElement

/-! # Determinant annihilators for linear and monomial relations -/

@[expose] public section

namespace CatLib

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If the rows of a square matrix `A` give relations among the elements
`x j` of a module, its determinant annihilates each element. The proof
combines the given relations using the corresponding row of the adjugate. -/
theorem det_smul_eq_zero_of_relations {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : Matrix I I R) (x : I → M) (relations : ∀ i, ∑ j, A i j • x j = 0) (i : I) :
    A.det • x i = 0 := by
  calc
    A.det • x i = ∑ j, (A.adjugate * A) i j • x j := by
      simp [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, ite_smul]
    _ = ∑ t, A.adjugate i t • ∑ j, A t j • x j := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [relations]

/-- In the proof of Theorem 3.1.19 the twists `θ j` satisfy monomial relations
whose exponent rows form a nonsingular integer matrix `A`. Each twist then has
finite order, with the same nonzero annihilating exponent `A.det`. -/
theorem torsion_of_monomial_relations {G : Type*} [CommGroup G]
    (A : Matrix I I ℤ) (θ : I → G) (hdet : A.det ≠ 0)
    (relations : ∀ i, ∏ j, (θ j) ^ (A i j) = 1) (j : I) : IsOfFinOrder (θ j) := by
  have additive (i : I) : ∑ j, A i j • Additive.ofMul (θ j) = 0 := by
    simpa only [ofMul_prod, ofMul_zpow, ofMul_one] using
      congrArg Additive.ofMul (relations i)
  exact isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨A.det, hdet, congrArg Additive.toMul (det_smul_eq_zero_of_relations A _ additive j)⟩

end CatLib
