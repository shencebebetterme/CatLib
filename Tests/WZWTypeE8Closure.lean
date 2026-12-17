/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:04:41 +08:00
-/
import CatLib.Modular.WZW.TypeE8Closure

/-! # Tensor support of E₈ from local adjoint steps -/

open CatLib CatLib.WZW DynkinType TypeE8 CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example (a : Weight E₈ 2) : a.twist ≠ (adjoint (k := 2) le_rfl).twist ^ 2 := by
  rw [sq]
  exact level_two_twist_gap a

example (h : E₈.LongestAction 2)
    (hz : ∀ a, Weight.WallSummandsVanish (by decide : 1 ≤ 2) a (adjoint le_rfl))
    (hd : DiagonalRetracts (k := 2) le_rfl) : h.AdjointSquareGap (adjoint le_rfl) :=
  squareGap le_rfl h hz rfl hd

example {k : ℕ} (hk : 3 ≤ k) (h : E₈.LongestAction k)
    (hz : ∀ a, Weight.WallSummandsVanish (by omega : 1 ≤ k) a (adjoint (by omega)))
    (hr : AdjointRetracts (k := k) (by omega)) : h.SurvivingClosed :=
  TypeE8.survivingClosed (by omega) h hz (by intro he; omega) hr

#print axioms TypeE8.level_two_twist_gap
#print axioms TypeE8.squareGap
#print axioms TypeE8.top_vanish
#print axioms TypeE8.adjoint_product_support
#print axioms TypeE8.survivingClosed_of_preferred
#print axioms TypeE8.survivingClosed
