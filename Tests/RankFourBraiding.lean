/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:25:49 +08:00
-/
module

import CatLib.Classification.RankFour.Braiding

/-! # Checks on all fifteen rows of the braided realizability test -/

open CatLib CategoryTheory CatLib.RankFour CatLib.FusionTable

example : (Finset.univ.filter fun m : Model => m.braidAllowed).card = 8 :=
  Model.braidAllowed_count

example (m : Model) : Nonempty (BraidedRealization.{1,0} ℂ m.table_laws) ↔
    Nonempty (RibbonRealization.{1,0} ℂ m.table_laws) :=
  m.braided_realization_iff.trans m.ribbon_realization_iff.symm

example : IsEmpty (BraidedRealization ℂ Model.evenPart2D2.table_laws) :=
  Model.evenPart2D2.no_braided_realization rfl

example : Nonempty (RibbonRealization.{1,0} ℂ Model.adjointSU2Level6.table_laws) :=
  Model.adjointSU2Level6.ribbon_realization_iff.mpr rfl

example {C : Type*} [Category* C] [FusionCategory ℂ C] (h : Model.adjointE8.Represents C) :
    IsEmpty (BraidedCategory C) :=
  Model.no_braiding_of_represents h rfl

#print axioms CatLib.RankFour.Model.braided_realization_iff
#print axioms CatLib.RankFour.Model.ribbon_realization_iff
#print axioms CatLib.RankFour.Model.braided_represents_iff
#print axioms CatLib.RankFour.braided_classification_of_rank_four
