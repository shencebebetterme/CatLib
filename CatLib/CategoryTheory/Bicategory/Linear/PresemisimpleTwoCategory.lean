/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Adjoints
/-
Presemisimple 2-categories.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.Additive
public import CatLib.TwoCategory.SimpleObject

@[expose] public section
/-!
# Presemisimple 2-categories

A presemisimple bicategory has semisimple hom categories, adjoints
and finite direct sum decompositions into objects with simple identity
1-cell. The endomorphism category of each simple object is then
automatically an infusion category. No field or choice of a skeleton is
needed to state these conditions.

See Douglas and Reutter, §1.2.
-/

namespace CategoryTheory.Bicategory

universe w' v u
variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The category of 1-endomorphisms of the object `A`, which is monoidal under composition of
1-morphisms with unit the identity 1-morphism of `A`, is an *infusion category*: it is a
semisimple category, each of its objects has a right dual and a left dual, which are a right
adjoint and a left adjoint 1-morphism, and its unit is a simple object. -/
def IsInfusionEnd (A : B) : Prop :=
  IsSemisimpleCategory (A ⟶ A) ∧ (∀ f : A ⟶ A, HasBothAdjoints f) ∧ Simple (𝟙 A)


/-- The structural part of presemisimplicity, shared by all ground fields. -/
structure Presemisimple (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] : Prop where
  isLocallySemisimple : IsLocallySemisimple B
  adjoints : CatLib.TwoCategory.HasAdjoints B
  decomposition : CatLib.TwoCategory.HasSimpleDecompositions B

/-- Endomorphisms of a simple object form an infusion category. -/
theorem Presemisimple.isInfusionEnd (h : Presemisimple B) (A : B)
    [CatLib.TwoCategory.SimpleObject A] : IsInfusionEnd A :=
  ⟨h.isLocallySemisimple.isSemisimpleCategory A A, h.adjoints.both, inferInstance⟩

end CategoryTheory.Bicategory
