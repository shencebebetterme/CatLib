/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:32 +08:00
-/
module

import CatLib.Classification.RankFive.RepA5.TensorClasses

/-! # Recognition of Rep(A₅) from the tensor rules alone -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory CatLib.RankFive FusionTable TensorCategory
universe u v

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table .repA5)
include h

example : Nonempty (SymmetricCategory C) ∧
    IsTensorEquivalent ℂ C (FDRep ℂ (alternatingGroup (Fin 5))) :=
  ⟨RepA5.admits_symmetry h,RepA5.tensor_normal_form h⟩

example : Nonempty (Unique (BraidedCategory C)) ∧ Nonempty (Unique (RibbonChoices C)) :=
  RepA5.unique_choices h

example [BraidedCategory C] (f : (e 1).rep ⟶ (e 1).rep ⊗ (e 1).rep) :
    f ≫ (β_ (e 1).rep (e 1).rep).hom = -f := by
  simpa using RepA5.crossing h 1 f

end

example :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ (table_laws .repA5))) = 1 ∧
    Function.Bijective (BraidedRealization.forgetBraiding.{u,v} ℂ (table_laws .repA5)) :=
  ⟨RepA5.card_tensor,RepA5.forgetBraiding_bijective⟩

example (P : Realization.{u,v} ℂ (table_laws .repA5)) :
    Nat.card (Quotient P.braidingSetoid) = 1 ∧ Nat.card (Quotient P.ribbonChoiceSetoid) = 1 :=
  ⟨RepA5.card_braidings P,RepA5.card_ribbon_choices P⟩

#print axioms RepA5.central_witness
#print axioms RepA5.tensor_normal_form
#print axioms RepA5.unique_choices
#print axioms RepA5.card_tensor
#print axioms RepA5.card_ribbon_choices
