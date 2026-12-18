/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:41:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairRange

/-! # Propagation of congruences between central restriction rows -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron
open Finset
open scoped Classical

/-- A short complementary column cannot support a nonzero contribution
from the rows missing the first label. -/
theorem propagate_residue {ι : Type*} [Fintype ι] (r l : ι → ℕ) {A B P m : ℕ}
    (cop : A.Coprime P) (dv : P ∣ A^2+B^2) (small : m < A^2*P^2)
    (multiple : P^2 ∣ m)
    (total : ∑ i, ((B : ℤ)*r i - A*l i)^2 = (m : ℤ))
    (hit : ∀ i, r i ≠ 0 → P ∣ A*r i+B*l i) :
    ∀ i, (P : ℤ)^2 ∣ ((B : ℤ)*r i-A*l i)*(A*r i+B*l i : ℤ) := by
  let w (i : ι) := (B : ℤ)*r i-A*l i
  have primary (i) (h : r i ≠ 0) : (P : ℤ) ∣ w i := by
    have h₁ : (P : ℤ) ∣ (A : ℤ)*r i+B*l i := by exact_mod_cast hit i h
    have h₂ : (P : ℤ) ∣ (A : ℤ)^2+B^2 := by exact_mod_cast dv
    apply (show IsCoprime (P : ℤ) A by exact_mod_cast cop.symm.isCoprime).dvd_of_dvd_mul_left
    rw [show (A : ℤ)*w i = B*((A : ℤ)*r i+B*l i)-((A : ℤ)^2+B^2)*l i by unfold w; ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_left h₂ _)
  let s := univ.filter fun i => r i = 0
  have rest : (P : ℤ)^2 ∣ ∑ i ∈ s, w i^2 := by
    have all : (P : ℤ)^2 ∣ ∑ i, w i^2 := by
      unfold w
      rw [total]
      exact_mod_cast multiple
    rw [← sum_add_sum_compl s] at all
    exact (dvd_add_left (dvd_sum fun i h => pow_dvd_pow_of_dvd
      (primary i (by simpa [s] using h)) 2)).mp all
  have eq : ∑ i ∈ s, w i^2 = (A : ℤ)^2 * ∑ i ∈ s, (l i : ℤ)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i h => by simp [w,(mem_filter.mp h).2,mul_pow]
  rw [eq] at rest
  have d : (P : ℤ)^2 ∣ ∑ i ∈ s, (l i : ℤ)^2 :=
    ((show IsCoprime (P : ℤ) A by exact_mod_cast cop.symm.isCoprime).pow).dvd_of_dvd_mul_left rest
  have bd : ∑ i ∈ s, w i^2 ≤ (m : ℤ) := by
    rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; positivity)
  intro i
  by_cases h : r i = 0
  · have z : l i = 0 := by
      by_contra ne
      have pos : 0 < ∑ j ∈ s, (l j : ℤ)^2 := sum_pos' (by intros; positivity)
        ⟨i,by simp [s,h],by positivity⟩
      rw [eq] at bd
      have le := (mul_le_mul_of_nonneg_left (Int.le_of_dvd pos d) (sq_nonneg (A : ℤ))).trans bd
      exact small.not_ge (by exact_mod_cast le)
    simp [h,z]
  rw [sq]
  exact mul_dvd_mul (primary i h) (by exact_mod_cast hit i h)

end CatLib.Frobenius.Tower.Perron
