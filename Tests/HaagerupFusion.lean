/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:39:24 +08:00
-/
module

import CatLib.Models.Haagerup.FusionRules
import CatLib.Classification.RankFour.Braiding

/-! # A non-braidable realization and its braided center -/

open CategoryTheory CatLib CatLib.RankFour CatLib.Haagerup

example : Nonempty (FusionTable.Realization.{1,0} ℂ Model.haagerupH1.table_laws) :=
  ⟨h1Realization⟩

example : IsEmpty (BraidedCategory H1) := Model.no_braiding_of_represents h1_represents rfl

noncomputable example : LinearBraidedEquivalence ℂ (Center H1) (Center Haagerup.Category) :=
  h1CenterEquivalence

#print axioms CatLib.FusionCategory.exists_numbering_of_dimensions
#print axioms CatLib.Haagerup.h1Realization
#print axioms CatLib.Haagerup.h1_represents
#print axioms CatLib.Haagerup.h1CenterEquivalence
