/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:26:10 +08:00
-/
module

import CatLib.Classification.RankFive.NonintegralDegenerate
import CatLib.Classification.RankFive.NoTwistedS4
import CatLib.Classification.RankFive.Integral.KleinTwenty

/-! # Recognition and obstructions for the degenerate rank-five cases -/

noncomputable section
open CatLib CategoryTheory CatLib.FusionTable CatLib.RankFive
attribute [local instance] Abelian.hasFiniteBiproducts

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) ↔
      Nat.card (SimpleClass C) = 5 ∧ ¬ IsMugerNondegenerate C ∧ ¬ IsIntegralFusion (C := C) ℂ :=
  adjointEight_iff

example : Nonempty (RibbonRealization.{1,0,0} ℂ (table_laws .adjointSU2Level8)) :=
  ⟨adjointEight⟩

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] :
    ¬ Relabels (categoryRule ℂ C) (table .lpr24) :=
  no_lpr24

#print axioms CatLib.FusionCenter.dual_crossing_eq
#print axioms CatLib.IsTannakian.skew_line_eq_zero
#print axioms CatLib.RankFive.no_lpr24
#print axioms CatLib.RankFive.Integral.Witness.not_klein20
#print axioms CatLib.RankFive.adjointEight_iff
#print axioms CatLib.RankFive.adjointEight
