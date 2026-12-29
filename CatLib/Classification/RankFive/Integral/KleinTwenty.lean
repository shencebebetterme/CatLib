/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:24:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.LargeSimple
public import CatLib.Classification.RankFive.NoKleinTwenty

/-! # Ruling out a Klein four group of lines at dimension twenty

The unbraided maximal near-group obstruction applies to each integral witness.
-/

@[expose] public section
namespace CatLib.RankFive.Integral
open CategoryTheory

/-- Four involutive lines and a single four-dimensional simple are
incompatible with a braiding. -/
theorem Witness.not_klein20 {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (w : Witness C .klein20) : False :=
  no_klein20 w.e w.rule

end CatLib.RankFive.Integral
