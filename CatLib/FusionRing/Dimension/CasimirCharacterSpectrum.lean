/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:26:31 +08:00
-/
module

public import CatLib.FusionRing.Dimension.CasimirSignBlocks
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Character rows diagonalize a partial Casimir

Restricting the sum to the positive half of a sign cover divides each
codegree by two. The columns of the transposed character table supply the
common eigenvectors for all the multiplication matrices.
-/

@[expose] public section
namespace CatLib.CasimirSignBlocks
open Matrix Polynomial
open scoped Matrix Polynomial
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Field K]

/-- The simultaneous eigenvalue rows determine the polynomial of a sum of
squares of symmetric multiplication matrices, with all multiplicities. -/
theorem character_casimir_charpoly (A : κ → Matrix ι ι K) (M : Matrix ι ι K)
    (row : κ → ι → K) (unit : IsUnit M) (sym : ∀ k, (A k)ᵀ = A k)
    (eigen : ∀ k, M*A k = diagonal (row k)*M) :
    (casimir A).charpoly = ∏ j, (X-C (∑ k, (row k j)^2)) := by
  let B := casimir A
  let g (j : ι) := ∑ k, (row k j)^2
  have eq (k : κ) : M*(A k*(A k)ᵀ) = diagonal (fun i => (row k i)^2)*M := by
    rw [sym,← mul_assoc,eigen,mul_assoc,eigen,← mul_assoc,Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  have d : diagonal g = ∑ k, diagonal (fun j => (row k j)^2) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.sum_apply,g,h]
  have total : M*B = diagonal g*M := by
    simp only [B,casimir,Finset.mul_sum,eq,d,Finset.sum_mul]
  obtain ⟨V,hV⟩ := unit
  have conjugate : (V : Matrix ι ι K)*B*(↑V⁻¹ : Matrix ι ι K) = diagonal g := by
    rw [hV,total,← hV,mul_assoc,Units.mul_inv,mul_one]
  rw [← Matrix.charpoly_units_conj V B,← Matrix.coe_units_inv,conjugate,Matrix.charpoly_diagonal]

end CatLib.CasimirSignBlocks
