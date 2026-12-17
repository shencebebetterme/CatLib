/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:17:14 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Closed
public import CatLib.Modular.WZW.AlcoveOrthogonality

/-! # Closure and characters from the E₈ adjoint rows

The adjoint first appears at level two. At the two lower levels every
label is the vacuum because all E₈ comarks are at least two.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem eq_vacuum_of_lt_two {k : ℕ} (hk : k < 2) (a : Weight E₈ k) :
    a = Weight.vacuum E₈ k := by
  have hc : ∀ i, 2 ≤ E₈.comark i := by decide
  apply Subtype.ext
  funext i
  exact Classical.byContradiction fun h => (Nat.not_le_of_gt hk) ((hc i).trans (a.comark_le i h))

variable (H : ∀ {k : ℕ} (hk : 2 ≤ k) (a : Weight E₈ k), Accurate a ∧ Solved hk a)
include H

theorem closed_of_rows (k : ℕ) : (E₈.longestAction k).SurvivingClosed := by
  by_cases hk : 2 ≤ k
  · exact closed_of_solved hk (fun a => (H hk a).2)
  intro a b
  apply (E₈.longestAction k).surviving_bounded_support a b
  rw [eq_vacuum_of_lt_two (by omega) b.val]
  simpa [level, Weight.vacuum] using a.val.property

theorem dimension_of_rows {k : ℕ} (h : E₈.LongestAction k) (a : Weight E₈ k) :
    h.dimension a = (a.qdim : ℂ) := by
  by_cases hk : 2 ≤ k
  · rw [← probeValue_dimension h]
    exact (H hk a).1
  rw [eq_vacuum_of_lt_two (by omega) a]
  exact h.minuscule_dimension _ (by intro i; simp)

theorem characters_of_rows {k : ℕ} (a : Weight E₈ k) : a.HasAlcoveCharacter :=
  (closed_of_rows H k).characters (dimension_of_rows H _) a

end CatLib.WZW.TypeE8
