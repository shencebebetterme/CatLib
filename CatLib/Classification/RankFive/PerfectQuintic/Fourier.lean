/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:05 +08:00
-/
module

public import CatLib.GroupTheory.FiniteFourier
public import CatLib.NumberTheory.QuinticConductor
public import CatLib.Classification.RankFive.PerfectQuintic.SecondMoment
import Mathlib.Tactic.Positivity

/-! # Fourier estimates in quintic degree

In Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§§6.4 and 14.2 (pp. 13–14 and 28), all nontrivial characters of the
dimension field have order five. Parseval and the dimension gap force
one of them to descend to level eleven, independently of the later
norm bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuintic
open Finset FiniteFourier QuinticConductor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [CommGroup G] [Fintype G] (x : G → ℝ)
    (card : Fintype.card G = 5) (total : ∑ i, x i = 1)

include card total in
private theorem weighted_bound (B : ℝ)
    (bound : ∀ η : G →* ℂˣ, η ≠ 1 →
      ‖∑ g, (η g : ℂ) * (x g : ℂ)‖ ^ 2 ≤ B) :
    5 * (∑ i, x i ^ 2) ≤ 1 + 4 * B := by
  let : Finite (G →* ℂˣ) := finite_dual G
  let := Fintype.ofFinite (G →* ℂˣ)
  let S : Finset (G →* ℂˣ) := univ.erase 1
  have c : S.card = 4 := by rw [card_erase_of_mem (mem_univ _), card_univ, card_dual, card]
  let y (η : G →* ℂˣ) := ‖∑ g, (η g : ℂ) * (x g : ℂ)‖ ^ 2
  have eq : ∑ η, y η = 5 * (∑ i, x i ^ 2) := by
    simpa only [card, Nat.cast_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      using parseval (fun g => (x g : ℂ))
  have u : y 1 = 1 := by simp [y, ← Complex.ofReal_sum, total]
  have t : ∑ η ∈ S, y η ≤ ∑ _ ∈ S, B :=
    sum_le_sum fun η h => bound η (mem_erase.mp h).1
  rw [sum_const, c, nsmul_eq_mul, Nat.cast_ofNat] at t
  rw [← eq, ← add_sum_erase _ y (mem_univ 1), u]
  exact add_le_add_right t _

variable {N : ℕ} [NeZero N] (π : (ZMod N)ˣ →* G) (onto : Function.Surjective π)
    (bound : ∀ η : G →* ℂˣ, η ≠ 1 → ‖∑ g, (η g : ℂ) * (x g : ℂ)‖ ^ 2 ≤
      1 / ((pullback π η).conductor : ℝ))

include card total onto bound

theorem quintic_conductor (small : x 1 < 1 / 25) :
    (∑ g, x g ^ 2) ≤ 3 / 11 ∧
      11 ∣ N ∧ ∀ h : 11 ∣ N, ∀ u : (ZMod N)ˣ, ZMod.unitsMap h u = 1 → π u = 1 := by
  have n : Nat.card G = 5 := by rw [Nat.card_eq_fintype_card, card]
  constructor
  · have a := weighted_bound x card total (1 / 11) (fun η h => by
      apply (bound η h).trans
      apply one_div_le_one_div_of_le (by norm_num)
      have size := conductor_sizes π onto n η h
      exact_mod_cast (by omega : 11 ≤ (pullback π η).conductor))
    linarith only [a]
  · by_contra bad
    have a := weighted_bound x card total (1 / 25) (fun η h => by
      apply (bound η h).trans
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast (le_of_not_gt fun t => bad (small_level π onto n η h t)))
    linarith only [a, moment_gap x card total 1 small]

end CatLib.RankFive.PerfectQuintic
