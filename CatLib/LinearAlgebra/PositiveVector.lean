/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:30:51 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive integral test vectors for symmetric matrices

For a symmetric matrix with nonpositive off-diagonal entries, a strictly
positive vector `v` with `A *ᵥ v > 0` certifies positive definiteness.
This is the symmetric case of the nonsingular M-matrix criterion.
-/

@[expose] public section
namespace CatLib
open Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℤ}

/-- The quadratic form of a symmetric matrix with nonpositive off-diagonal entries
satisfies `∑ i, (Av)ᵢ vᵢ xᵢ² ≤ (vx)ᵀ A (vx)` for componentwise products. -/
theorem weighted_diagonal_le_quadratic (hs : A.IsSymm)
    (ho : ∀ i j, i ≠ j → A i j ≤ 0) (v x : ι → ℤ) (hv : ∀ i, 0 ≤ v i) :
    ∑ i, (A *ᵥ v) i * v i * x i ^ 2 ≤ (v * x) ⬝ᵥ (A *ᵥ (v * x)) := by
  let f (i j : ι) := A i j * v j * v i * x i ^ 2
  let g (i j : ι) := v i * x i * (A i j * (v j * x j))
  have pair (i j : ι) : f i j + f j i ≤ g i j + g j i := by
    by_cases h : i = j
    · subst j; exact le_of_eq (by unfold f g; ring)
    have h₀ := mul_nonpos_of_nonpos_of_nonneg (ho i j h)
      (mul_nonneg (mul_nonneg (hv i) (hv j)) (sq_nonneg (x i - x j)))
    unfold f g
    rw [hs.apply i j]
    linarith only [h₀]
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pair i j
  simp only [Finset.sum_add_distrib] at H
  rw [Finset.sum_comm (f := fun i j => f j i), Finset.sum_comm (f := fun i j => g j i)] at H
  have E : ∑ i, ∑ j, f i j ≤ ∑ i, ∑ j, g i j := by omega
  simpa only [f, g, mulVec, dotProduct, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum] using E

/-- A symmetric integral matrix with nonpositive off-diagonal entries is positive
definite if it takes one strictly positive integral vector to a strictly positive vector. -/
theorem posDef_of_positive_vector (hs : A.IsSymm)
    (ho : ∀ i j, i ≠ j → A i j ≤ 0) (v : ι → ℤ)
    (hv : ∀ i, 0 < v i) (hAv : ∀ i, 0 < (A *ᵥ v) i) :
    A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simpa using hs.apply i j
  intro x hx
  let p := ∏ i, v i
  have hp : 0 < p := Finset.prod_pos fun i _ => hv i
  let y (i : ι) := p / v i * x i
  have ey : v * y = p • x := by
    ext i
    change v i * (p / v i * x i) = p * x i
    rw [← mul_assoc, Int.mul_ediv_cancel' (Finset.dvd_prod_of_mem v (Finset.mem_univ i))]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hy : y i ≠ 0 := by
    intro h
    have e := congrFun ey i
    change v i * y i = p * x i at e
    rw [h, mul_zero] at e
    exact mul_ne_zero hp.ne' hi e.symm
  have hp' : 0 < (v * y) ⬝ᵥ (A *ᵥ (v * y)) :=
    lt_of_lt_of_le (Finset.sum_pos'
      (fun j _ => mul_nonneg (mul_pos (hAv j) (hv j)).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (mul_pos (hAv i) (hv i)) (sq_pos_of_ne_zero hy)⟩)
      (weighted_diagonal_le_quadratic hs ho v y fun j => (hv j).le)
  rw [ey, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_pos_iff_of_pos_left hp, mul_pos_iff_of_pos_left hp] at hp'
  simpa using hp'

end CatLib
