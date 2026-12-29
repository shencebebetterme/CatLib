/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:40:57 +08:00
-/
module

import CatLib.Classification.RankFour.AdjointSixClasses

/-! # The two level-six adjoint categories and their two orientations -/

open CategoryTheory CatLib CatLib.RankFour.AdjointSix CatLib.FusionTable
set_option backward.isDefEq.respectTransparency false

example : Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ laws)) = 2 ∧
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ laws)) = 2 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ laws)) = 2 :=
  ⟨tensor_count,braided_count,ribbon_count⟩

example : ∃! q, (ribbon_classes.classesEquiv q).val = (Real.sqrt 2 : ℂ) := by
  apply (ribbon_classes.existsUnique_class_iff _).mp
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

example : ∃! q, (tensor_classes.classesEquiv q).val = -(Real.sqrt 2 : ℂ) := by
  apply (tensor_classes.existsUnique_class_iff _).mp
  rw [neg_sq]
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

example (P : Realization ℂ laws) :
    Nat.card (BraidedCategory P.C) = 2 ∧ Nat.card (RibbonChoices P.C) = 2 ∧
      Nat.card {q // BraidedRealization.forgetBraiding ℂ laws q =
        Quotient.mk (Realization.tensorSetoid ℂ laws) P} = 1 :=
  ⟨card_braidings P.labels P.table_eq,card_ribbonChoices P.labels P.table_eq,braiding_fiber _⟩

example (P : BraidedRealization ℂ laws) :
    @Matches P.C P.C _ _ _ _ P.labels (swap.trans P.labels) P.braiding (reverseBraiding P.C) :=
  reverse_swap P.labels P.table_eq

example (P : Realization ℂ laws) :
    ∃! b : BraidedCategory P.C, orientation P.labels P.table_eq b = Complex.I :=
  (orientation_exists_iff P.labels P.table_eq _).mpr Complex.I_sq

example (P : RibbonRealization ℂ laws) : ¬ P.ribbon.IsModular ℂ :=
  not_modular P.labels P.table_eq P.ribbon

#print axioms CatLib.RankFour.AdjointSix.tensor_iff
#print axioms CatLib.RankFour.AdjointSix.braided_iff
#print axioms CatLib.RankFour.AdjointSix.ribbon_iff
#print axioms CatLib.RankFour.AdjointSix.tensor_count
#print axioms CatLib.RankFour.AdjointSix.braided_count
#print axioms CatLib.RankFour.AdjointSix.ribbon_count
#print axioms CatLib.RankFour.AdjointSix.reverse_swap
#print axioms CatLib.RankFour.AdjointSix.degenerate
