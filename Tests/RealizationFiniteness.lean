/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:03:26 +08:00
-/
module

import CatLib.FusionCategory.Grothendieck.PseudoUnitaryClasses
import CatLib.FusionCategory.Grothendieck.RealizationUniverses

/-! # Unnumbered and marked realizations in arbitrary universes -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionTable
universe u v u' v' w
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

example :
    Finite (Quotient (Realization.markedSetoid.{u,v} k h)) ∧
    Finite (Quotient (Realization.tensorSetoid.{u,v} k h)) ∧
    Finite (Quotient (BraidedRealization.braidedSetoid.{u,v} k h)) ∧
    Finite (Quotient (RibbonRealization.ribbonSetoid.{u,v} k h)) :=
  ⟨Realization.finite_marked k h, Realization.finite_tensor k h,
    BraidedRealization.finite_braided k h, RibbonRealization.finite_ribbon k h⟩

example :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} k h)) ≤
      Nat.card (Quotient (Realization.markedSetoid.{u,v} k h)) := by
  let := Realization.finite_marked.{u,v} k h
  exact Nat.card_le_card_of_surjective _ (Realization.forgetMarking_surjective k h)

example :
    Quotient (Realization.tensorSetoid.{max u w,max v w,w} k h) ≃
      Quotient (Realization.tensorSetoid.{max u' w,max v' w,w} k h) :=
  Realization.tensorClassesResize.{u,v,u',v'} k h

example (x : Quotient (RibbonRealization.ribbonSetoid.{max u w,max v w,w} k h)) :
    BraidedRealization.braidedClassesResize.{u,v,u',v'} k h
        (RibbonRealization.forgetRibbon k h x) =
      RibbonRealization.forgetRibbon k h (RibbonRealization.ribbonClassesResize.{u,v,u',v'} k h x) :=
  RibbonRealization.braidedClassesResize_forgetRibbon.{u,v,u',v'} k h x

#print axioms Realization.tensorClassesResize_forgetMarking
#print axioms BraidedRealization.tensorClassesResize_forgetBraiding
#print axioms RibbonRealization.braidedClassesResize_forgetRibbon
#print axioms Realization.finite_marked
#print axioms Realization.finite_tensor
#print axioms BraidedRealization.finite_braided
#print axioms RibbonRealization.finite_ribbon
#print axioms Realization.pseudoUnitaryClasses
#print axioms Realization.tensor_count_perron
