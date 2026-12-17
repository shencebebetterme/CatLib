/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:55:08 +08:00
-/
import CatLib.Modular.WZW.SurvivingSteps

/-! # Surviving labels without a Weyl character assumption -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory

variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

example (a : Weight t k) (b : h.Survivor) (le : a.val ≤ b.val.val) : h.dimension a ≠ 0 :=
  h.dimension_ne_zero_of_le le b.property

example (a b : h.Survivor) (hs : t.level a.val.val + t.level b.val.val ≤ k) :
    simpleSupport h.survivingSupport (h.survivingLine a ⊗ h.survivingLine b) :=
  h.surviving_bounded_support a b hs

example (e : t.LongestAction 0) : e.SurvivingClosed := by
  apply e.survivingClosed_iff_fundamental.mpr
  intro i
  exact ((Nat.not_le.mpr (t.comark_pos i.val.val)) i.val.property).elim

#print axioms DynkinType.LongestAction.dimension_ne_zero_of_sum
#print axioms DynkinType.LongestAction.dimension_ne_zero_of_le
#print axioms DynkinType.LongestAction.generates_survivors
#print axioms DynkinType.LongestAction.surviving_bounded_support
#print axioms DynkinType.LongestAction.survivingClosed_iff_fundamental
