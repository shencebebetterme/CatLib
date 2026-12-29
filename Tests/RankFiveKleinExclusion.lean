/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:09:28 +08:00
-/
module

import CatLib.Classification.RankFive.NoKleinTwenty

/-! # Maximal near groups without a braiding or a given pivot -/

noncomputable section
open CatLib CatLib.RankFive CategoryTheory

example {C : Type*} [Category* C] [FusionCategory ℂ C] (e : Fin 5 ≃ SimpleClass C) :
    categoryTable ℂ e ≠ Integral.Residual.klein20.record.rule :=
  no_klein20 e

#print axioms CatLib.RankFive.no_klein20
