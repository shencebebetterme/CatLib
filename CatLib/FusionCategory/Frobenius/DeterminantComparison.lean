/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:55:56 +08:00
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Choosing filtrations by determinant comparison

The numerical part of §7 of Hexagon 2612.01644v2 is independent of how
the norms on the subquotients are made. All determinant values here are
additive. The normalized discrepancy is denoted by `b`.
-/

public section
namespace CatLib.Frobenius
open Finset

/-- Choose a piece and the better order of its two filtrations. The
normalized weights sum to one. The improvement is at least the weighted
sum of all positive changes, since the first refinement has mean `b`. -/
theorem exists_better_refinement {ι : Type*} [Fintype ι] (w p q : ι → ℝ)
    (hw : ∀ i, 0 < w i) (mass : ∑ i, w i = 1) (b : ℝ) (mean : ∑ i, w i * p i = b) :
    ∃ i, ∑ j, w j * max (q j - p j) 0 ≤ max (p i) (q i) - b := by
  have hs : (univ : Finset ι).Nonempty := by
    by_contra! h
    rw [h, sum_empty] at mass
    exact zero_ne_one mass
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j ↦ max (p j) (q j)) hs
  refine ⟨i, ?_⟩
  calc
    _ = ∑ j, (w j * max (p j) (q j) - w j * p j) := by
      apply sum_congr rfl
      intro j _
      rw [← mul_sub]
      rcases le_total (p j) (q j) with h | h
      · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    _ ≤ _ := by
      rw [sum_sub_distrib, mean]
      refine sub_le_sub ?_ le_rfl
      calc
        _ ≤ ∑ j, w j * max (p i) (q i) :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hi j hj) (hw j).le
        _ = _ := by rw [← sum_mul, mass, one_mul]

/-- Estimate (7.2). At each level the next choices depend on the current
subquotient. One step controls the entire defect `d i U`, for example
`∑ j ∈ range n, wT ^ j * θ i U j`, with all earlier choices fixed. -/
theorem exists_small_defect {m : ℕ} (hm : 0 < m) {C ξ : ℝ} (hξ : 0 < ξ)
    {W : ℕ → Type*} (start : W 0) (b d : ∀ i, W i → ℝ)
    (hb : ∀ i, i ≤ m → ∀ U, |b i U| ≤ C)
    (step : ∀ i, i < m → ∀ U, ∃ V, d i U ≤ ξ * (b (i+1) V - b i U)) :
    ∃ i < m, ∃ U, d i U ≤ 2 * C * ξ / m := by
  by_contra! bad
  have advance (n : ℕ) (hn : n ≤ m) (hn₀ : 0 < n) :
      ∃ U, n * (2 * C * ξ / m) < ξ * (b n U - b 0 start) := by
    induction n with
    | zero => exact (lt_irrefl _ hn₀).elim
    | succ n ih =>
      have prev : ∃ U, n * (2 * C * ξ / m) ≤ ξ * (b n U - b 0 start) := by
        by_cases h : n = 0
        · subst n
          exact ⟨start, by simp⟩
        · obtain ⟨U, hu⟩ := ih (Nat.le_of_succ_le hn) (Nat.pos_of_ne_zero h)
          exact ⟨U, hu.le⟩
      obtain ⟨U, hu⟩ := prev
      obtain ⟨V, hv⟩ := step n hn U
      exact ⟨V, by push_cast; linarith [bad n hn U]⟩
  obtain ⟨U, hu⟩ := advance m le_rfl hm
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at hu
  have h := mul_le_mul_of_nonneg_left
    (sub_le_sub (abs_le.mp (hb m le_rfl U)).2 (abs_le.mp (hb 0 (Nat.zero_le m) start)).1) hξ.le
  linarith

/-- The determinant loss along the successive contractions is bounded by
the sum of the defects. This uses the same outer quotients in every term. -/
theorem contraction_loss_le (n : ℕ) (v θ : ℕ → ℝ)
    (step : ∀ j < n, v j - v (j+1) ≤ θ j) :
    v 0 - v n ≤ ∑ j ∈ range n, θ j := by
  rw [← sum_range_sub' v n]
  exact sum_le_sum fun j hj ↦ step j (mem_range.mp hj)

/-- The final two choices in Lemma 7.1. The comparison constant `c`
must be uniform in `n`, while the size of the auxiliary sum, absorbed
into `A n`, may grow arbitrarily fast with `n`. -/
theorem contraction_gain_nonpos (δ c : ℝ) (A : ℕ → ℝ)
    (estimate : ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m → n * δ - c ≤ A n / m) :
    δ ≤ 0 := by
  by_contra! hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (max (c / δ) 0)
  have hp : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hn)
  have h : 0 < n * δ - c := sub_pos.mpr ((div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hn))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (A n / (n * δ - c)) 0)
  have hp' := lt_of_le_of_lt (le_max_right _ _) hm
  have he := (le_div_iff₀ hp').mp (estimate n hp m (by exact_mod_cast hp'))
  exact ((div_lt_iff₀' h).mp ((le_max_left _ _).trans_lt hm)).not_ge he

end CatLib.Frobenius
