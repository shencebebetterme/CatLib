/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The clauses of a presemisimple 2-category, in terms of the classes for bicategories.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
public import CatLib.CategoryTheory.Linear.FiniteSemisimple
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ZeroObject

@[expose] public section
/-! # The clauses of a presemisimple 2-category -/

universe w' w v u

namespace CategoryTheory

open Limits

namespace Bicategory

variable {k : Type w'} [Field k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]

/-- A presemisimple 2-category is a locally semisimple bicategory. -/
theorem Presemisimple.isLocallySemisimple (h : Presemisimple k B) : IsLocallySemisimple B :=
  { homBiproducts := fun a b => (h.1 a b).toHasFiniteBiproducts
    whiskerLeft_add := CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add
    add_whiskerRight := CatLib.TwoCategory.LocallyAdditive.add_whiskerRight
    isSemisimpleCategory := h.1 }

/-- Every 1-morphism of a presemisimple 2-category has a right adjoint. -/
theorem Presemisimple.isLeftAdjoint (h : Presemisimple k B) {a b : B} (f : a ⟶ b) :
    IsLeftAdjoint f :=
  let ⟨_, ⟨adj⟩⟩ := (h.2.1 f).1
  IsLeftAdjoint.mk adj

/-- A simple object of a bicategory with linear structure over `k` and pointed categories of
1-morphisms is a simple object of the linear 2-category. -/
theorem IsSimple.isSimpleObject [LocallyPointed B] {X : B} (hX : IsSimple X) :
    IsSimpleObject k X :=
  ⟨hX.1, fun A f hf => (hX.2 A f hf).imp id (isEquivalence_iff_exists_equivalence f).2⟩

/-- A simple object of a linear 2-category is a simple object of the bicategory. -/
theorem IsSimpleObject.isSimple [LocallyPointed B] {X : B} (hX : IsSimpleObject k X) :
    IsSimple X :=
  ⟨hX.1, fun A f hf => (hX.2 A f hf).imp id (isEquivalence_iff_exists_equivalence f).1⟩

/-- The identity 1-morphism of a simple object of a presemisimple 2-category is simple. -/
theorem Presemisimple.simple_id_of_isSimple (h : Presemisimple k B) {X : B} (hX : IsSimple X) :
    Simple (𝟙 X) :=
  haveI := h.1.locallyPointed
  (h.2.2.2 X hX.isSimpleObject).2.2

end Bicategory

end CategoryTheory
