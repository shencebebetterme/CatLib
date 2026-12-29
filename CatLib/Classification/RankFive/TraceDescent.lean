/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:25:17 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Descent from a rational complementary spectrum

The ordered cyclic trace inequality of S. Palcoux, *Grothendieck rings
of complex fusion categories: rank 5*, §6.1, forces the weights on a
quadratic or cubic orbit to coincide if the first ratio is below one.
The elementary trace and norm bounds then contradict that strict inequality.
-/

@[expose] public section
namespace CatLib.RankFive
set_option maxHeartbeats 480000

private theorem ordered_triple {x y z a b c : ℝ}
    (h : x ≤ y) (i : y ≤ z) (u : a ≤ b) (v : a < c)
    (w : x * a + y * b + z * c ≤ z * a + x * b + y * c)
    (w' : x * a + y * b + z * c ≤ y * a + z * b + x * c) :
    x = y ∧ y = z := by
  have l : y = z := by
    apply i.antisymm
    by_contra! e
    linarith only [w,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u),
      mul_pos (sub_pos.mpr e) (sub_pos.mpr v)]
  refine ⟨h.antisymm ?_,l⟩
  rw [← l] at w'
  by_contra! e
  linarith only [w',mul_pos (sub_pos.mpr e) (sub_pos.mpr v)]

/-- A strictly minimal ratio below one would force equal weights and
then violate the lower bound on the norm. -/
theorem dimension_descent {k : ℕ} [NeZero k] (q a : Fin k → ℝ)
    (h : k = 2 ∨ k = 3) (hq : ∀ i, 0 < q i) (hmin : ∀ i, q 0 ≤ q i)
    (ha : ∀ i, 0 < a i) (amin : ∀ i, a 0 ≤ a i)
    (strict : a 0 < 1 → ∀ i, i ≠ 0 → a 0 < a i)
    (norm : 1 ≤ ∏ i, a i) (trace : ∑ i, q i * a i ≤ ∑ i, q i)
    (cyc : ∀ p : Equiv.Perm (Fin k), p ^ k = 1 → ∑ i, q i * a i ≤ ∑ i, q (p i) * a i) :
    1 ≤ a 0 := by
  by_contra! lt
  rcases h with rfl|rfl
  · simp only [Fin.prod_univ_two,Fin.sum_univ_two] at norm trace
    have h1 : 1 < a 1 := by nlinarith only [norm, mul_pos (sub_pos.mpr lt) (ha 1)]
    have t : 2 < a 0 + a 1 := by nlinarith only [norm, mul_pos (sub_pos.mpr lt) (sub_pos.mpr h1)]
    nlinarith only [trace,mul_pos (hq 0) (sub_pos.mpr t),
      mul_nonneg (sub_nonneg.mpr (hmin 1)) (sub_nonneg.mpr h1.le)]
  · have w := cyc (finRotate 3) (by decide +kernel)
    have v := cyc (finRotate 3)⁻¹ (by decide +kernel)
    simp only [Fin.prod_univ_three,Fin.sum_univ_three] at norm trace w v
    change _ ≤ q 1 * a 0 + q 2 * a 1 + q 0 * a 2 at w
    change _ ≤ q 2 * a 0 + q 0 * a 1 + q 1 * a 2 at v
    have d : q 0 = q 1 ∧ q 0 = q 2 := by
      rcases le_total (q 1) (q 2) with h|h
      · obtain ⟨b,c⟩ := ordered_triple (hmin 1) h (amin 1) (strict lt 2 (by intro u; cases congrArg Fin.val u)) v w
        exact ⟨b,b.trans c⟩
      obtain ⟨b,c⟩ := ordered_triple (hmin 2) h (amin 2) (strict lt 1 (by intro u; cases congrArg Fin.val u))
        (by linarith only [w]) (by linarith only [v])
      exact ⟨b.trans c,b⟩
    rw [← d.1,← d.2] at trace
    have t : a 0 + a 1 + a 2 ≤ 3 := by
      apply le_of_mul_le_mul_left _ (hq 0)
      linarith only [trace]
    have b : (a 1 + a 2)^2 ≤ (3 - a 0)^2 := by
      exact pow_le_pow_left₀ (add_pos (ha 1) (ha 2)).le (by linarith only [t]) 2
    have p : 4 * (a 1 * a 2) ≤ (3 - a 0)^2 := by
      nlinarith only [sq_nonneg (a 1 - a 2),b]
    have u := mul_pos (sq_pos_of_pos (sub_pos.mpr lt)) (show 0 < 4 - a 0 by linarith only [lt])
    nlinarith only [norm, mul_le_mul_of_nonneg_left p (ha 0).le,u]

end CatLib.RankFive
