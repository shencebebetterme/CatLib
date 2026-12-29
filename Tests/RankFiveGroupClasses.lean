/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:36:41 +08:00
-/
module

import CatLib.Classification.RankFive.RepD14.Classes
import CatLib.Classification.RankFive.RepAffine20.Classes
import CatLib.Classification.RankFive.RepFrobenius21.Classes
import CatLib.Classification.RankFive.RepA5.Classes
import CatLib.Classification.RankFive.RepS4.Classes

/-! # Braided and ribbon classifications for five integral group tables -/

noncomputable section
open CatLib CatLib.RankFive CategoryTheory FusionTable

example :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repD14))) = 3 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repD14))) = 3 ∧
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repD14)) :=
  ⟨RepD14.card_braided,RepD14.card_ribbon,RepD14.forgetRibbon_bijective⟩

example :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repAffine20))) = 1 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repAffine20))) = 1 ∧
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repAffine20)) :=
  ⟨RepAffine20.card_braided,RepAffine20.card_ribbon,RepAffine20.forgetRibbon_bijective⟩

example :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repFrobenius21))) = 1 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repFrobenius21))) = 1 ∧
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repFrobenius21)) :=
  ⟨RepFrobenius21.card_braided,RepFrobenius21.card_ribbon,RepFrobenius21.forgetRibbon_bijective⟩

example :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repA5))) = 1 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repA5))) = 1 ∧
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repA5)) :=
  ⟨RepA5.card_braided,RepA5.card_ribbon,RepA5.forgetRibbon_bijective⟩

example :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repS4))) = 2 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repS4))) = 2 ∧
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repS4)) :=
  ⟨RepS4.card_braided,RepS4.card_ribbon,RepS4.forgetRibbon_bijective⟩

example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table .repS4) :
    ∃! b, Nonempty (LinearBraidedEquivalence ℂ C (RepS4.Model b)) :=
  RepS4.braided_normal_form h

example (b : Bool) :
    Nonempty (LinearBraidedEquivalence ℂ (RepS4.Model b) (FDRep ℂ (Equiv.Perm (Fin 4)))) ↔
      b = false :=
  RepS4.model_ordinary_iff b

#print axioms CatLib.RankFive.RepD14.card_ribbon
#print axioms CatLib.RankFive.RepAffine20.card_ribbon
#print axioms CatLib.RankFive.RepFrobenius21.card_ribbon
#print axioms CatLib.RankFive.RepA5.card_ribbon
#print axioms CatLib.RankFive.RepS4.card_ribbon
#print axioms CatLib.RankFive.RepS4.model_ordinary_iff
