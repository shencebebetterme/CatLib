/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:56:36 +08:00
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

/-! # A strict spectral cutoff from a positive eigenvector -/

@[expose] public section

namespace CatLib.PositiveMatrix

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The quadratic form of a symmetric nonnegative matrix is bounded above by
the eigenvalue of any everywhere positive eigenvector. -/
theorem quadratic_le_of_positive_vector (B : Matrix ι ι ℝ) (d x : ι → ℝ) (D : ℝ)
    (hs : ∀ i j, B i j = B j i) (hn : ∀ i j, 0 ≤ B i j) (hd : ∀ i, 0 < d i)
    (he : ∀ i, ∑ j, B i j * d j = D * d i) :
    x ⬝ᵥ (B *ᵥ x) ≤ D * ∑ i, x i ^ 2 := by
  let v (i : ι) := x i / d i
  let w (i j : ι) := B i j * d i * d j
  have hv (i) : d i * v i = x i := by dsimp [v]; field_simp [(hd i).ne']
  have hw (i j) : 0 ≤ w i j := mul_nonneg (mul_nonneg (hn i j) (hd i).le) (hd j).le
  have weight (i) : ∑ j, w i j = D*(d i)^2 := by
    calc
      _ = (∑ j, B i j * d j)*d i := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; dsimp [w]; ring
      _ = _ := by rw [he]; ring
  have left : ∑ i, ∑ j, w i j * (v i)^2 = D * ∑ i, x i^2 := by
    simp only [← Finset.sum_mul, weight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hv i]
    ring
  have right : ∑ i, ∑ j, w i j * (v j)^2 = D * ∑ i, x i^2 := by
    rw [Finset.sum_comm, ← left]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [w]
    rw [hs j i]
    ring
  have total : 2 * (x ⬝ᵥ (B *ᵥ x)) ≤ (∑ i, ∑ j, w i j * (v i)^2) + ∑ i, ∑ j, w i j * (v j)^2 := by
    simp only [dotProduct,mulVec,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h := mul_nonneg (hw i j) (sq_nonneg (v i-v j))
    calc
      _ = 2 * w i j * v i * v j := by rw [← hv i, ← hv j]; dsimp only [w]; ring
      _ ≤ _ := by linarith
  rw [left,right] at total
  linarith

/-- A scalar strictly above the positive eigenvalue gives a positive-definite
shift, hence strictly positive determinants on every principal submatrix. -/
theorem posDef_shift_of_positive_vector (B : Matrix ι ι ℝ) (d : ι → ℝ) {D limit : ℝ}
    (hs : ∀ i j, B i j = B j i) (hn : ∀ i j, 0 ≤ B i j) (hd : ∀ i, 0 < d i)
    (he : ∀ i, ∑ j, B i j * d j = D * d i) (hD : D < limit) :
    (Matrix.diagonal (fun _ : ι => limit) - B).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.sub
    · exact Matrix.isHermitian_diagonal _
    · ext i j
      simpa using hs j i
  · intro x hx
    have hxpos : 0 < ∑ i, x i^2 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    have hlt := mul_lt_mul_of_pos_right hD hxpos
    have hle := quadratic_le_of_positive_vector B d x D hs hn hd he
    rw [sub_mulVec, dotProduct_sub, sub_pos]
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal] at hle ⊢
    have val : ∑ i, x i * (limit * x i) = limit * ∑ i, x i^2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    linarith

end CatLib.PositiveMatrix
