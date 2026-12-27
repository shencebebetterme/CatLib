/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Lying in the same component is an equivalence relation on the simple objects of a presemisimple
2-category.
-/
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ComponentDim
public import CatLib.CategoryTheory.Bicategory.Presemisimple.Simple
public import CatLib.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory

@[expose] public section
/-! # Components of a presemisimple 2-category -/

universe w' w v u

namespace CategoryTheory.Bicategory

open Limits
open CatLib.TwoCategory (SimpleObject)

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- Equivalent simple objects lie in one component. -/
theorem simpleComponents_mk_eq_of_equivalence [CatLib.TwoCategory.LocallyAdditive C] {X Y : {X : C // SimpleObject X}}
    (he : Nonempty (Bicategory.Equivalence X.1 Y.1)) :
    (Quot.mk SameComponent X : SimpleComponents C) = Quot.mk _ Y := by
  obtain ⟨e⟩ := he
  have := X.property
  refine Quot.sound ⟨e.hom, fun hz => Simple.not_isZero (𝟙 X.val) ?_⟩
  exact (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerRight e.inv hz).of_iso e.unit

theorem SameComponent.refl (X : {X : C // SimpleObject X}) : SameComponent X X := by
  let := X.property
  exact CatLib.TwoCategory.Linked.refl X.val

variable {X Y Z : {X : C // SimpleObject X}}

theorem SameComponent.symm (hC : Presemisimple C) (h : SameComponent X Y) :
    SameComponent Y X := by
  let := hC.isLocallySemisimple
  let := hC.adjoints
  exact CatLib.TwoCategory.Linked.symm h

/-- Whiskering the split counit makes the second nonzero arrow a
retract of an arrow factoring through the composite. -/
theorem SameComponent.trans (hC : Presemisimple C) (h₁ : SameComponent X Y)
    (h₂ : SameComponent Y Z) : SameComponent X Z := by
  let := hC.isLocallySemisimple
  let := hC.adjoints
  let := hC.isLocallySemisimple.isSemisimpleCategory Y.1 Y.1
  let := Y.property
  exact CatLib.TwoCategory.Linked.trans_of_schur h₁ h₂

variable (C) in
/-- In a presemisimple 2-category, lying in the same component is an equivalence relation on the
simple objects. -/
theorem sameComponent_equivalence (hC : Presemisimple C) :
    _root_.Equivalence (SameComponent (C := C)) :=
  ⟨SameComponent.refl, SameComponent.symm hC, SameComponent.trans hC⟩

/-- In a presemisimple 2-category, two simple objects have the same class in the set of
components exactly when they lie in the same component. -/
theorem simpleComponents_mk_eq_iff (hC : Presemisimple C) :
    (Quot.mk SameComponent X : SimpleComponents C) = Quot.mk SameComponent Y ↔
      SameComponent X Y :=
  ⟨fun h => (sameComponent_equivalence C hC).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

end CategoryTheory.Bicategory
