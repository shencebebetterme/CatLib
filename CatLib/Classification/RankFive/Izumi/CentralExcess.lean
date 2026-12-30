/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:34:52 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralRestrictions

/-! # The cubic contribution from the remaining labels -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi.Row

theorem cubic_bound (r : Row) (lo : 0 ≤ excess r) (h : excess r ≤ 2) (w : weight r = 0 ∨ weight r ^ 2 = 1) :
    |cubic r| ≤ 15 / 64 * (excess r : ℝ) := by
  have δ : difference r = -1 ∨ difference r = 0 ∨ difference r = 1 := by
    unfold excess at h
    have : difference r ^ 2 ≤ 3 := by rcases w with e|e <;> rw [e] at h <;> omega
    by_contra! a
    have b : difference r ≤ -2 ∨ 2 ≤ difference r := by omega
    rcases b with b|b <;> nlinarith
  have bound (q : difference r ≠ 0) : mass ≤ 15 * size r := by
    have p : 1 ≤ heavy r := by unfold difference at q; unfold heavy; omega
    have hp : (1 : ℝ) ≤ heavy r := by exact_mod_cast p
    have l : 0 ≤ (light r : ℝ) := by positivity
    unfold size mass
    nlinarith [heavyDim_gt]
  have pos (q : difference r ≠ 0) : 0 < size r :=
    by have s := bound q; unfold mass at s; linarith [heavyDim_gt]
  rcases w with w|w
  · unfold cubic left right excess
    rw [w]
    rcases eq_or_ne (difference r) 0 with eq|ne
    · simp [eq]
    have m : 0 < mass := by unfold mass; linarith [heavyDim_gt]
    have s := pos ne
    have d : difference r = -1 ∨ difference r = 1 := by omega
    rcases d with d|d <;> rw [d] <;>
      norm_num [abs_div,abs_mul,abs_of_pos s,abs_of_pos m] <;>
      rw [div_le_iff₀ s] <;> linarith [bound ne]
  · have c : weight r = 1 ∨ weight r = -1 := sq_eq_one_iff.mp w
    have ne : difference r ≠ 0 := by unfold excess at lo; rw [w] at lo; intro h; norm_num [h] at lo
    have d : difference r = -1 ∨ difference r = 1 := by omega
    rcases c with c|c <;> rcases d with d|d <;> norm_num [cubic,left,right,excess,c,d]

end CatLib.RankFive.Izumi.Row
