/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:15:30 +08:00
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The reciprocal norm bound in degree five

A variant of the argument of Palcoux, *Grothendieck rings of complex
fusion categories, rank 5*, §14.2 (p. 28). The extremal coordinate
is less than 1/25. Of the other four, at most one is at most 1/8.
Lower bounds on the second moment use a common tangent on the
unconstrained coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuintic
open Finset
open scoped Classical
set_option maxHeartbeats 630000

variable {G : Type*} [Fintype G] (x : G → ℝ)
    (card : Fintype.card G = 5) (total : ∑ i, x i = 1)
    (moment : ∑ i, x i ^ 2 ≤ 3 / 11)
    (e : G) (small : x e < 1 / 25)

include card total

private theorem tangent (r : ℝ) (s : Finset G) :
    (∑ i ∈ s, (x i - r) ^ 2) + 2 * r - 5 * r ^ 2 ≤ ∑ i, x i ^ 2 := by
  have a : ∑ i ∈ s, (x i - r) ^ 2 ≤ ∑ i, (x i - r) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have b (i : G) : (x i - r) ^ 2 = x i ^ 2 - (2 * r) * x i + r ^ 2 := by ring
  simp_rw [b] at a ⊢
  rw [sum_add_distrib, sum_sub_distrib] at a
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, total, sum_const, sum_const,
    card_univ, card] at a
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const]
  norm_num at a ⊢
  linarith only [a]

include small in
theorem moment_gap : 29 / 125 < ∑ i, x i ^ 2 := by
  have t := tangent x card total (6 / 25) {e}
  rw [sum_singleton] at t
  nlinarith only [small, t, sq_nonneg (x e - 1 / 25)]

include moment

private theorem reciprocal_min (j : G) (ne : j ≠ e)
    (close : x j ≤ x e + 2 * Real.sqrt (x e)) : 1 / 324 < x e := by
  by_contra! le
  have rt : Real.sqrt (x e) ≤ 1 / 18 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have t := (tangent x card total (143 / 486) {j, e}).trans moment
  rw [sum_pair ne] at t
  nlinarith only [t, le, rt, close, sq_nonneg (x e - 1 / 324), sq_nonneg (x j - 37 / 324)]

include small

private theorem reciprocal_second (j : G) (ne : j ≠ e) : 1 / 16 < x j := by
  by_contra! le
  have t := (tangent x card total (3 / 10) {j, e}).trans moment
  rw [sum_pair ne] at t
  nlinarith only [t, small, le, sq_nonneg (x e - 1 / 25), sq_nonneg (x j - 1 / 16)]

private theorem reciprocal_third {j k : G} (hj : j ≠ e) (hk : k ≠ e) (ne : k ≠ j)
    (le : x j ≤ x k) : 1 / 8 < x k := by
  by_contra! bound
  have t := (tangent x card total (7 / 20) {k, j, e}).trans moment
  rw [sum_insert (by simp [ne, hk]), sum_pair hj] at t
  nlinarith only [t, small, le, bound, sq_nonneg (x e - 1 / 25),
    sq_nonneg (x j - 1 / 8), sq_nonneg (x k - 1 / 8)]

theorem reciprocal_product (j : G) (ne : j ≠ e)
    (close : x j ≤ x e + 2 * Real.sqrt (x e)) :
    1 / 11 ^ 6 < ∏ i, x i := by
  let s : Finset G := univ.erase e
  have se : j ∈ s := mem_erase.mpr ⟨ne, mem_univ _⟩
  have ns : s.card = 4 := by
    dsimp [s]
    rw [ card_erase_of_mem (mem_univ _), card_univ, card]
  obtain ⟨b, hb, least⟩ := exists_min_image s x ⟨j, se⟩
  let t := s.erase b
  have nt : t.card = 3 := by dsimp [t]; rw [card_erase_of_mem hb, ns]
  have bound (k : G) (hk : k ∈ t) : 1 / 8 < x k := by
    obtain ⟨dist, mem⟩ := mem_erase.mp hk
    exact reciprocal_third x card total moment e small (mem_erase.mp hb).1
      (mem_erase.mp mem).1 dist (least k mem)
  obtain ⟨c, hc, gt⟩ : ∃ c ∈ t, 1 / 5 < x c := by
    by_contra! le
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < t.card)
    have bz := (least z (mem_erase.mp hz).2).trans (le z hz)
    have t1 : (∑ i ∈ t, x i) ≤ ∑ _ ∈ t, (1 / 5 : ℝ) := sum_le_sum le
    rw [sum_const, nt, nsmul_eq_mul] at t1
    have te : (∑ i ∈ t, x i) + x b + x e = 1 := by
      dsimp only [t, s]
      rw [sum_erase_add _ _ hb, sum_erase_add _ _ (mem_univ _), total]
    norm_num at t1
    linarith only [small, t1, bz, te]
  have lower : (1 / 8 : ℝ) ^ 2 ≤ ∏ i ∈ t.erase c, x i := by
    have lo : (∏ _ ∈ t.erase c, (1 / 8 : ℝ)) ≤ ∏ i ∈ t.erase c, x i :=
      prod_le_prod₀ (fun _ _ => by norm_num) (fun i hi => (bound i (mem_erase.mp hi).2).le)
    rw [prod_const, card_erase_of_mem hc, nt] at lo
    exact lo
  have eb := reciprocal_min x card total moment e j ne close
  have bb := reciprocal_second x card total moment e small b (mem_erase.mp hb).1
  calc
    _ < (1 / 8 : ℝ) ^ 2 * (1 / 5) * (1 / 16) * (1 / 324) := by norm_num
    _ ≤ (∏ i ∈ t.erase c, x i) * x c * x b * x e := by
      exact mul_le_mul (mul_le_mul (mul_le_mul lower gt.le (by norm_num)
        (le_trans (by norm_num) lower)) bb.le (by norm_num) (mul_nonneg (by linarith)
          (by linarith))) eb.le (by norm_num)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    _ = _ := by rw [prod_erase_mul _ _ hc, prod_erase_mul _ _ hb, prod_erase_mul _ _ (mem_univ _)]

end CatLib.RankFive.PerfectQuintic
