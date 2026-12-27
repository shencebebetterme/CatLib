/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Braid/Homological/Rel/RigidStandard.
-/
module

public import CatLib.BraidGroup.Disc.TripleTurn
public import CatLib.BraidGroup.LawrenceKrammer.Homology.Relative.RigidTurn

@[expose] public section

/-!
# The lifts of the rigid half turns of the standard punctures

For the disc with its `n` standard punctures, the half twist `CatLib.DiscBraid.halfTwist n i` turns the disc
with diameter `[p_i, p_{i+1}]` rigidly by half a turn, and the half turn
`CatLib.DiscBraid.tripleHalfTwist n i hi` about `p_{i+1}` turns the disc with diameter `[p_i, p_{i+2}]`
rigidly by half a turn.  This file collects what the lift rules of
`CatLib/BraidGroup/LawrenceKrammer/Homology/Relative/RigidTurn.lean` need for these two homeomorphisms: the
positions of the standard punctures relative to the two rigid discs, and the fact that the lift
of a half twist is the identity above a pair of points outside the twist.

## Main results

* `CatLib.DiscBraid.standardPunctures_sub_standardCoord_succ`,
  `CatLib.DiscBraid.card_filter_standardPunctures_succ`: the standard punctures in the disc with diameter
  `[p_i, p_{i+2}]` are `p_i`, `p_{i+1}`, `p_{i+2}`, and the others are outside the twist.
* `CatLib.DiscBraid.LKCover.proj_lift_mk`: the configuration under the lift of a point.
* `CatLib.DiscBraid.LKCover.lift_halfTwist_of_le`: the lift of a half twist away from its disc.
-/

open Metric

open scoped Real

namespace CatLib.DiscBraid

/- Additional source: Lemmas/CatLib.DiscBraid/Homological/TwistEigenclass, midpoint bounds. -/
theorem standardCoord_sub_standardMid_cases (n i j : ℕ) {ρ : ℝ}
    (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ) (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) :
    ((j = i ∨ j = i + 1) ∧ ‖(standardCoord n j : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2) ∨
      ((j ≠ i ∧ j ≠ i + 1) ∧ ρ ≤ ‖(standardCoord n j : ℂ) - (standardMid n i : ℂ)‖) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h3 : 1 / ((n : ℝ) + 1) ≤ ρ / 2 := by
    have e : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    linarith
  rw [norm_standardCoord_sub_standardMid]
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · right
    refine ⟨⟨by omega, by omega⟩, h₂.trans ?_⟩
    rw [div_le_div_iff_of_pos_right hn]
    have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · left
    refine ⟨Or.inl rfl, ?_⟩
    rw [sub_self, mul_zero, zero_sub, abs_neg, abs_one]
    exact h3
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
    · left
      refine ⟨Or.inr heq.symm, ?_⟩
      have h' : (j : ℝ) = (i : ℝ) + 1 := by exact_mod_cast heq.symm
      rw [h', add_sub_cancel_left, mul_one]
      norm_num
      simpa using h3
    · right
      refine ⟨⟨by omega, by omega⟩, h₂.trans ?_⟩
      rw [div_le_div_iff_of_pos_right hn]
      have h' : (i : ℝ) + 2 ≤ j := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- For a radius `ρ` between `2 / (n + 1)` and `3 / (n + 1)`, every standard puncture lies in the
disc of radius `ρ / 2` about the midpoint of `p_i` and `p_{i+1}` or at distance at least `ρ`
from the midpoint. -/
theorem standardPunctures_sub_standardMid (n i : ℕ) {ρ : ℝ} (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ)
    (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) (p : ball (0 : ℂ) 1) (hp : p ∈ standardPunctures n) :
    ‖(p : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - (standardMid n i : ℂ)‖ := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
  rw [← hj]
  rcases standardCoord_sub_standardMid_cases n i j h₁ h₂ with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- Count the marked points of a disc selecting a consecutive block of indices. -/
theorem card_filter_interval {n i d : ℕ} (hi : i + d ≤ n) (c : ℂ) (r : ℝ)
    (h : ∀ j, ‖(standardCoord n j : ℂ) - c‖ ≤ r ↔ i ≤ j ∧ j < i+d) :
    ((standardPunctures n).filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ r).card = d := by
  let f (j : ℕ) (hj : j ∈ Finset.Ico i (i+d)) : Fin n :=
    ⟨j, (Finset.mem_Ico.mp hj).2.trans_le hi⟩
  have e : (Finset.Ico i (i+d)).card = d := by simp
  refine Eq.trans ?_ e
  symm
  apply Finset.card_bij (fun j hj =>
    (⟨(stdConf n 1).val (f j hj),mem_ball_zero_iff.mpr ((stdConf n 1).property.2 _)⟩ : ball (0 : ℂ) 1))
  · intro j hj
    apply Finset.mem_filter.mpr
    constructor
    · rw [standardPunctures,Set.Finite.mem_toFinset]
      exact ⟨f j hj,rfl⟩
    · exact (h j).mpr (Finset.mem_Ico.mp hj)
  · intro j hj k hk he
    exact congrArg Fin.val ((stdConf n 1).property.1 (congrArg Subtype.val he))
  · intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨j,hj⟩ := mem_punctures_standardPunctures.1 ⟨p,hp,rfl⟩
    rw [← hj] at hp'
    exact ⟨j,Finset.mem_Ico.mpr ((h _).mp hp'),Subtype.ext hj⟩

theorem card_filter_standardPunctures {n i : ℕ} (hi : i + 1 < n) {ρ : ℝ}
    (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ) (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) :
    ((standardPunctures n).filter fun p : ball (0 : ℂ) 1 =>
      ‖(p : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2).card = 2 := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h₁
  apply card_filter_interval (i := i) (by omega)
  intro j
  rcases standardCoord_sub_standardMid_cases n i j h₁ h₂ with ⟨hj,h⟩|⟨hj,h⟩
  · exact iff_of_true h (by omega)
  · exact iff_of_false ((half_lt_self hρ).trans_le h).not_ge (by omega)

/-- The distance between two standard punctures. -/
theorem norm_standardCoord_sub_standardCoord (n j k : ℕ) :
    ‖(standardCoord n j : ℂ) - (standardCoord n k : ℂ)‖ =
      2 * |(j : ℝ) - k| / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, standardCoord, standardCoord,
    ← sub_div, abs_div, abs_of_pos hn]
  congr 1
  rw [show 2 * (j : ℝ) + 1 - n - (2 * (k : ℝ) + 1 - n) = 2 * ((j : ℝ) - k) by ring, abs_mul,
    abs_two]

/-- Each standard puncture lies in the disc of radius `2 / (n + 1)` about `p_{i+1}`, which
happens exactly for `p_i`, `p_{i+1}` and `p_{i+2}`, or at distance at least `4 / (n + 1)` from
`p_{i+1}`. -/
theorem standardCoord_sub_standardCoord_succ_cases (n i j : ℕ) :
    ((j = i ∨ j = i + 1 ∨ j = i + 2) ∧
        ‖(standardCoord n j : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤ 4 / ((n : ℝ) + 1) / 2) ∨
      ((j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 2) ∧
        4 / ((n : ℝ) + 1) ≤ ‖(standardCoord n j : ℂ) - (standardCoord n (i + 1) : ℂ)‖) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_standardCoord_sub_standardCoord, div_div, div_le_div_iff_of_pos_right hn,
    show 4 / (((n : ℝ) + 1) * 2) = 2 / ((n : ℝ) + 1) by field_simp; norm_num,
    div_le_div_iff_of_pos_right hn]
  push_cast
  by_cases h : j = i ∨ j = i + 1 ∨ j = i + 2
  · left
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl | rfl
    · rw [show (j : ℝ) - ((j : ℝ) + 1) = -1 by ring]
      norm_num
    · push_cast
      rw [sub_self]
      norm_num
    · push_cast
      rw [show (i : ℝ) + 2 - ((i : ℝ) + 1) = 1 by ring]
      norm_num
  · right
    rw [not_or, not_or] at h
    refine ⟨h, ?_⟩
    rcases Nat.lt_or_ge j i with hlt | hge
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h2 : i + 3 ≤ j := by omega
      have h' : (i : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast h2
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- Every standard puncture lies in the disc of radius `2 / (n + 1)` about `p_{i+1}` or at
distance at least `4 / (n + 1)` from `p_{i+1}`. -/
theorem standardPunctures_sub_standardCoord_succ (n i : ℕ) (p : ball (0 : ℂ) 1)
    (hp : p ∈ standardPunctures n) :
    ‖(p : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤ 4 / ((n : ℝ) + 1) / 2 ∨
      4 / ((n : ℝ) + 1) ≤ ‖(p : ℂ) - (standardCoord n (i + 1) : ℂ)‖ := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
  rw [← hj]
  rcases standardCoord_sub_standardCoord_succ_cases n i j with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- Exactly three standard punctures lie in the disc of radius `2 / (n + 1)` about
`p_{i+1}`. -/
theorem card_filter_standardPunctures_succ {n i : ℕ} (hi : i + 2 < n) :
    ((standardPunctures n).filter fun p : ball (0 : ℂ) 1 =>
      ‖(p : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤ 4 / ((n : ℝ) + 1) / 2).card = 3 := by
  have hρ : (0 : ℝ) < 4 / ((n : ℝ) + 1) := by positivity
  apply card_filter_interval (i := i) (by omega)
  intro j
  rcases standardCoord_sub_standardCoord_succ_cases n i j with ⟨hj,h⟩|⟨hj,h⟩
  · exact iff_of_true h (by omega)
  · exact iff_of_false ((half_lt_self hρ).trans_le h).not_ge (by omega)

namespace LKCover

/-- The configuration under the lift of a point of the cover above `{x, y}` is `{g x, g y}`. -/
theorem proj_lift_mk {P : Finset (ball (0 : ℂ) 1)} (g : discHomeoGroup P)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (ξ : LKCover P) (hξ : proj P ξ = PairConfig.mk P x y hxP hyP hxy) :
    proj P (lift P g ξ) = PairConfig.mk P (g.1 x) (g.1 y) ((g.2.2 x).not.2 hxP)
      ((g.2.2 y).not.2 hyP) (fun h => hxy (g.1.injective h)) := by
  have h := (isLift_liftFun P g).2.1 ξ
  rw [hξ] at h
  exact h

variable {n : ℕ} {x y : closedBall (0 : ℂ) 1}

/-- **The lift of a half twist away from its disc.**  The lift of the half twist `σ_i` fixes the
points of the cover above the pairs of points at distance at least `2 / (n + 1)` from the
midpoint of `p_i` and `p_{i+1}`. -/
theorem lift_halfTwist_of_le (i : Fin (n - 1))
    (hxP : (x : ℂ) ∉ punctures (standardPunctures n))
    (hyP : (y : ℂ) ∉ punctures (standardPunctures n)) (hxy : x ≠ y)
    (hx : 2 / ((n : ℝ) + 1) ≤ ‖(x : ℂ) - (standardMid n i : ℂ)‖)
    (hy : 2 / ((n : ℝ) + 1) ≤ ‖(y : ℂ) - (standardMid n i : ℂ)‖)
    (ξ : LKCover (standardPunctures n))
    (hξ : proj (standardPunctures n) ξ = PairConfig.mk (standardPunctures n) x y hxP hyP hxy) :
    lift (standardPunctures n) (halfTwist n i) ξ = ξ :=
  lift_rotate_pi_of_le (c := (standardMid n i : ℂ)) (ρ := 2 / ((n : ℝ) + 1)) (by positivity)
    (norm_standardMid_add_le i.isLt (two_div_le_three_div n)) (halfTwist n i) (fun z => rfl)
    (standardPunctures_sub_standardMid n i le_rfl (two_div_le_three_div n)) hxP hyP hxy hx hy ξ hξ

end LKCover

end CatLib.DiscBraid
