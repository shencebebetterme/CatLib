/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:06:58 +08:00
-/
module

import CatLib.Classification.RankFive.RepAffine20.TensorClasses

/-! # Tensor recognition of the affine rule of order twenty -/

noncomputable section
open CatLib CategoryTheory CatLib.RankFive FusionTable TensorCategory
universe u v

example {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table .repAffine20) :
    Nonempty (SymmetricCategory C) ∧ IsTensorEquivalent ℂ C (FDRep ℂ Affine20) :=
  ⟨RepAffine20.admits_symmetry h,RepAffine20.tensor_normal_form h⟩

example {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table .repAffine20) :
    Nonempty (Unique (BraidedCategory C)) ∧ Nonempty (Unique (RibbonChoices C)) :=
  RepAffine20.unique_choices h

example :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ (table_laws .repAffine20))) = 1 ∧
    Function.Bijective (BraidedRealization.forgetBraiding.{u,v} ℂ (table_laws .repAffine20)) :=
  ⟨RepAffine20.card_tensor,RepAffine20.forgetBraiding_bijective⟩

example (P : Realization.{u,v} ℂ (table_laws .repAffine20)) :
    Nat.card (Quotient P.braidingSetoid) = 1 ∧ Nat.card (Quotient P.ribbonChoiceSetoid) = 1 :=
  ⟨RepAffine20.card_braidings P,RepAffine20.card_ribbon_choices P⟩

#print axioms RepAffine20.tensor_normal_form
#print axioms RepAffine20.unique_choices
#print axioms RepAffine20.card_tensor
#print axioms RepAffine20.card_ribbon_choices
