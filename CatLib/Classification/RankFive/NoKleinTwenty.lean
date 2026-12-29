/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:08:49 +08:00
-/
module

public import CatLib.Classification.RankFive.KleinTwenty.Descent

/-! # The Klein four maximal near-group table has no categorification

The proof works over the complex numbers, without assuming a braiding
or a chosen pivotal structure.
-/

@[expose] public section
namespace CatLib.RankFive
open CategoryTheory

theorem no_klein20 {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 5 ≃ SimpleClass C)
    (h : categoryTable ℂ e = Integral.Residual.klein20.record.rule) : False := by
  let := Fintype.ofEquiv (Fin 5) e
  exact KleinTwenty.exclude h

end CatLib.RankFive
