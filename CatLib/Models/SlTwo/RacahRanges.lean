/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:02:33 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFrame
public import CatLib.Models.SlTwo.GeneratorPentagon

/-! # Positive quantum integer factors of a fundamental pentagon

The six external channels put five of the shifted frame differences in
`1,…,k+1`. Their quantum numbers are therefore positive for all four
orientations, including the boundary weights.
-/

@[expose] public section
namespace CatLib.SlTwo.Racah

variable {k : ℕ} {a b c e x p z t : Weight k}

set_option maxHeartbeats 1500000 in
/-- All five indices used in `M`, `U`, and `V` lie strictly between
the consecutive zeros `0` and `k+2` of the quantum integer. -/
theorem frame_ranges (hk : 1 ≤ k) (hab : (channels k).allows a b x)
    (hxc : (channels k).allows x c p) (hpe : (channels k).allows p ⟨1, by omega⟩ e)
    (hcz : (channels k).allows c ⟨1, by omega⟩ z) (hbz : (channels k).allows b z t)
    (hat : (channels k).allows a t e) :
    let w := frame k a b c e x p z t
    (1 ≤ w.u-w.s ∧ w.u-w.s ≤ k+1) ∧
    (1 ≤ w.l-w.r+1 ∧ w.l-w.r+1 ≤ k+1) ∧
    (1 ≤ w.m-w.r+1 ∧ w.m-w.r+1 ≤ k+1) ∧
    (1 ≤ w.v-w.i+1 ∧ w.v-w.i+1 ≤ k+1) ∧
    (1 ≤ w.v-w.j+1 ∧ w.v-w.j+1 ≤ k+1) := by
  rw [allows_one_iff hk] at hpe hcz
  rw [allows_iff, fusion_eq_one_iff] at hab hxc hbz hat
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hab
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hxc
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hbz
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hat
  rcases hpe with hp | hp <;> rcases hcz with hz | hz
  · have hp' : ¬ e < p := show ¬ e.val < p.val by omega
    have hz' : c < z := show c.val < z.val by omega
    simp only [frame, hp', hz', decide_true, decide_false, Frame.orient, base]
    omega
  · have hp' : ¬ e < p := show ¬ e.val < p.val by omega
    have hz' : ¬ c < z := show ¬ c.val < z.val by omega
    simp only [frame, hp', hz', decide_false, Frame.orient, base]
    omega
  · have hp' : e < p := show e.val < p.val by omega
    have hz' : c < z := show c.val < z.val by omega
    simp only [frame, hp', hz', decide_true, Frame.orient, base]
    omega
  · have hp' : e < p := show e.val < p.val by omega
    have hz' : ¬ c < z := show ¬ c.val < z.val by omega
    simp only [frame, hp', hz', decide_true, decide_false, Frame.orient, base]
    omega

end CatLib.SlTwo.Racah
