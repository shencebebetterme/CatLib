/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:46:30 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.NonSelfDualMass

/-! # Multiplicities forced by the twist-one mass

For the induced object of a nonidentity invertible, the restriction
column has squared norm at most five. The overlapping summands with
the induced unit have twist one. When their total multiplicity is 5−p
and their total dimension is at most a pth of the induced dimension,
there are no repetitions among them for p = 2 or p = 3.

See S. Palcoux, hexagon 2611.00986v3, §7.1, p. 14.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory Finset
open scoped Classical
set_option maxHeartbeats 650000

section
variable {B : Type*} [Fintype B] (A : Finset B) (m : B → ℕ) (d : B → ℝ)
    (z : B → ℂ)

local notation "w" => (fun b : B => (m b : ℝ) * d b)

/-- The columns with nonunit twist must contain at least one summand,
and at least two if the unit-twist part has mass below one half. -/
private theorem tail_bound {p : ℕ} (prime : p = 2 ∨ p = 3)
    (positive : ∀ b, 0 < d b)
    (overlap : ∑ b ∈ A, m b = 5-p)
    (circle : ∀ b, ‖z b‖ = 1) (twist : ∀ b ∈ A, z b = 1)
    (bound : (p : ℝ) * ∑ b ∈ A, w b ≤ ∑ b, w b)
    (moment : ∑ b, (w b : ℂ) * z b = 0) :
    p - 1 ≤ ∑ b ∈ Aᶜ, m b ^ 2 := by
  let s := (Aᶜ).filter fun b => m b ≠ 0
  let M := ∑ b ∈ A, w b
  have pos : 0 < M := by
    have ne : ∃ b ∈ A, m b ≠ 0 := by
      by_contra! h
      rw [sum_eq_zero h] at overlap
      omega
    obtain ⟨b,hb,nz⟩ := ne
    exact sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (positive j).le)
      ⟨b,hb,mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz)) (positive b)⟩
  have eq : ∑ b ∈ s, (w b : ℂ) * z b = -(M : ℂ) := by
    rw [← sum_add_sum_compl A] at moment
    have inner : ∑ b ∈ A, (w b : ℂ) * z b = (M : ℂ) := by
      rw [show M = ∑ b ∈ A, w b from rfl,Complex.ofReal_sum]
      exact sum_congr rfl fun b hb => by rw [twist b hb,mul_one]
    rw [inner] at moment
    refine (sum_subset (filter_subset _ _) ?_).trans (eq_neg_of_add_eq_zero_right moment)
    intro b hb nh
    have zero : m b = 0 := by simpa [s,hb] using nh
    simp [zero]
  have ne : s.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at eq
    exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr pos.ne')) eq.symm
  have le : s.card ≤ ∑ b ∈ Aᶜ, m b ^ 2 := by
    rw [← show ∑ _b ∈ s, (1:ℕ) = s.card by simp]
    exact (sum_le_sum (s := s) (g := fun b => m b ^ 2) (fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (mem_filter.mp hi).2))).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  apply le_trans _ le
  have pos' := card_pos.mpr ne
  rcases prime with rfl|rfl
  · omega
  by_contra! small
  obtain ⟨b,hb⟩ := card_eq_one.mp (show s.card = 1 by omega)
  rw [hb,sum_singleton] at eq
  have n := congrArg norm eq
  rw [norm_mul,circle,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (positive b).le),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pos] at n
  have tail : ∑ b ∈ Aᶜ, w b = M := by
    rw [← show ∑ b ∈ s, w b = ∑ b ∈ Aᶜ, w b from sum_subset (filter_subset _ _) (by
      intro i hi miss
      have zero : m i = 0 := by simpa [s,hi] using miss
      simp [zero]),hb,sum_singleton,n]
  rw [← sum_add_sum_compl A,tail] at bound
  change (3 : ℕ) * M ≤ M + M at bound
  push_cast at bound
  linarith

theorem overlap_bounds {p : ℕ} (prime : p = 2 ∨ p = 3)
    (positive : ∀ b, 0 < d b)
    (overlap : ∑ b ∈ A, m b = 5-p) (gram : ∑ b, m b ^ 2 ≤ 5)
    (circle : ∀ b, ‖z b‖ = 1) (twist : ∀ b ∈ A, z b = 1)
    (bound : (p : ℝ) * ∑ b ∈ A, w b ≤ ∑ b, w b)
    (moment : ∑ b, (w b : ℂ) * z b = 0) (b : B) (hb : b ∈ A) :
    m b ≤ 1 ∧ ((p : ℝ) * d b = ∑ b, w b → m b = 0) := by
  have tail := tail_bound A m d z prime positive overlap circle twist bound moment
  rw [← sum_add_sum_compl A,← add_sum_erase _ _ hb] at gram
  rw [← add_sum_erase _ _ hb] at overlap
  have le : ∑ i ∈ A.erase b, m i ≤ ∑ i ∈ A.erase b, m i ^ 2 :=
    sum_le_sum fun i _ => Nat.le_self_pow (by decide) _
  have small : m b ≤ 1 := by
    by_contra! big
    have gap : m b + 2 ≤ m b ^ 2 := by nlinarith
    omega
  refine ⟨small,fun eq => ?_⟩
  by_contra ne
  have one : m b = 1 := by omega
  have more : ∃ i ∈ A.erase b, m i ≠ 0 := by
    by_contra! all
    rw [sum_eq_zero all] at overlap
    omega
  obtain ⟨i,hi,nonzero⟩ := more
  have extra : 0 < ∑ j ∈ A.erase b, w j :=
    sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (positive j).le)
      ⟨i,hi,mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nonzero)) (positive i)⟩
  rw [← eq,← add_sum_erase _ _ hb,one,Nat.cast_one,one_mul] at bound
  have pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ extra) pos)

end
end CatLib.RankFive
