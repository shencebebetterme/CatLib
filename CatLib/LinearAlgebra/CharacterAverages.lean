/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:22:41 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Orthogonality for characters of a symmetric multiplication table -/

@[expose] public section
noncomputable section

namespace CatLib

open Matrix
open scoped Matrix

variable {ι F : Type*} [Fintype ι] [Field F]

/-- Two distinct characters of a table whose multiplication matrices are
symmetric are orthogonal for the bilinear coordinate pairing. -/
theorem symmetric_table_characters_orthogonal (t : ι → ι → ι → F)
    (symm : ∀ i j k, t i j k = t i k j) {a b : ι → F}
    (ha : ∀ i j, a i * a j = ∑ k, t i j k * a k)
    (hb : ∀ i j, b i * b j = ∑ k, t i j k * b k) (hne : a ≠ b) :
    a ⬝ᵥ b = 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  suffices eq : a i * (a ⬝ᵥ b) = b i * (a ⬝ᵥ b) from
    (mul_eq_mul_right_iff.mp eq).resolve_left hi
  calc
    _ = ∑ j, ∑ k, t i j k * a k * b j := by
      simp only [dotProduct, Finset.mul_sum, ← mul_assoc, ha, Finset.sum_mul]
    _ = ∑ k, ∑ j, a k * (t i k j * b j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [symm i j k]; ring
    _ = ∑ k, a k * (b i * b k) := by simp_rw [← Finset.mul_sum, ← hb]
    _ = _ := by simp only [dotProduct, Finset.mul_sum, mul_left_comm]

/-- A complete table of distinct characters of a symmetric multiplication
table has diagonal row Gram matrix with the formal codegrees on the diagonal. -/
theorem symmetric_character_gram [DecidableEq ι] (t : ι → ι → ι → F)
    (symm : ∀ i j k, t i j k = t i k j) (R : Matrix ι ι F)
    (mult : ∀ s i j, R s i * R s j = ∑ k, t i j k * R s k)
    (distinct : Function.Injective R) :
    R * R.transpose = diagonal fun s => ∑ i, R s i ^ 2 := by
  ext i j
  change R i ⬝ᵥ R j = _
  by_cases h : i=j
  · subst j
    simp [dotProduct,pow_two]
  · rw [symmetric_table_characters_orthogonal t symm (mult i) (mult j) (distinct.ne h)]
    simp [h]

/-- With as many pairwise orthogonal characters as labels, their matrix
times its weighted transpose is the identity. The other product, evaluated
in the unit row, gives the trace weights. -/
theorem character_weighted_columns [DecidableEq ι] (u : ι) (R : Matrix ι ι F)
    (unit : ∀ i, R i u = 1) (D : ι → F) (diag : ∀ i, R i ⬝ᵥ R i = D i)
    (nz : ∀ i, D i ≠ 0) (orth : ∀ i k, i ≠ k → R i ⬝ᵥ R k = 0) (j : ι) :
    (∑ i, R i j / D i) = if j = u then 1 else 0 := by
  let B := R.transpose * diagonal (fun i => (D i)⁻¹)
  have hb (l i : ι) : B l i = R i l * (D i)⁻¹ := Matrix.mul_diagonal _ _ _ _
  have inv : R * B = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    simp_rw [hb, ← mul_assoc]
    rw [← Finset.sum_mul]
    change (R i ⬝ᵥ R k) * _ = _
    by_cases e : i = k
    · subst k
      simp [diag,nz]
    · rw [orth i k e]
      simp [e]
  have back : B * R = 1 := mul_eq_one_comm.mp inv
  have col := congrArg (fun M : Matrix ι ι F => M u j) back
  simpa [Matrix.mul_apply,hb,unit,div_eq_mul_inv,mul_comm,Matrix.one_apply,eq_comm] using col

end CatLib
