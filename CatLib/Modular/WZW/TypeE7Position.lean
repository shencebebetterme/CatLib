/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:35:41 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Phase
public import CatLib.Modular.WZW.TypeE7Steps

/-! # Phase intervals for the E₇ vector probe

The highest position exceeds every other one by less than two periods.
Only four letters can cross a period and they form a strictly ordered
chain, so at most one can have the same phase as the highest letter.
-/

@[expose] public section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
variable {k : ℕ}

private theorem interval (a : Weight .E₇ k) (j : Fin 28) (hj : j ≠ 0) :
    position a.val j < position a.val 0 ∧
    position a.val 0 - position a.val j < 4 * (E₇.shiftedLevel k : ℤ) ∧
    (2 * (E₇.shiftedLevel k : ℤ) ≤ position a.val 0 - position a.val j →
      5 ≤ a.val 6 ∧ (j = 11 ∨ j = 19 ∨ j = 22 ∨ j = 25)) := by
  have ha := a.property
  rw [level_eq] at ha
  rw [shiftedLevel,show E₇.dualCoxeter = 18 from by decide]
  fin_cases j
  · exact (hj rfl).elim
  all_goals norm_num [position,twicePair,simpleCoeff]; omega

theorem position_top (a : Weight .E₇ k) (j : Fin 28) (hj : j ≠ 0) :
    position a.val j < position a.val 0 ∧
    position a.val 0 - position a.val j < 4 * (E₇.shiftedLevel k : ℤ) :=
  ⟨(interval a j hj).1,(interval a j hj).2.1⟩

theorem position_wrap (a : Weight .E₇ k) (j : Fin 28)
    (h : 2 * (E₇.shiftedLevel k : ℤ) ≤ position a.val 0 - position a.val j) :
    5 ≤ a.val 6 ∧ (j = 11 ∨ j = 19 ∨ j = 22 ∨ j = 25) :=
  (interval a j (by rintro rfl; have := E₇.shiftedLevel_pos k; omega)).2.2 h

theorem position_chain (a : Fin 7 → ℕ) :
    position a 25 < position a 22 ∧ position a 22 < position a 19 ∧
      position a 19 < position a 11 := by
  norm_num [position,twicePair,simpleCoeff]

theorem wrap_unique (a : Weight .E₇ k) (i j : Fin 28)
    (hi : 2 * (E₇.shiftedLevel k : ℤ) = position a.val 0 - position a.val i)
    (hj : 2 * (E₇.shiftedLevel k : ℤ) = position a.val 0 - position a.val j) :
    i = j := by
  have hc := position_chain a.val
  rcases (position_wrap a i hi.le).2 with rfl|rfl|rfl|rfl <;>
    rcases (position_wrap a j hj.le).2 with rfl|rfl|rfl|rfl <;> omega

end CatLib.WZW.TypeE7
