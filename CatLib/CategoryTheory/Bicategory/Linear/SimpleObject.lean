/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simple objects of a linear 2-category.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.Additive

@[expose] public section
/-!
# Simple objects of a linear 2-category

A 1-morphism `f : A ⟶ X` of a bicategory is fully faithful when composition with it is a fully
faithful functor from the 1-morphisms into `A` to the 1-morphisms into `X`
(`CategoryTheory.Bicategory.IsFullyFaithful`); such a 1-morphism presents `A` as a subobject of
`X`.  An object of a linear 2-category is simple when it is not a zero object and has no
subobjects besides the zero objects and itself.

## Main definitions

* `CategoryTheory.Bicategory.IsSimpleObject`: an object of a linear 2-category that is not a zero
  object and into which every fully faithful 1-morphism is an equivalence or has a zero object as
  its source.
-/

namespace CategoryTheory.Bicategory

universe w w' v u

/-- An object `X` of a linear 2-category `B` over a field `k`, whose categories of 1-morphisms
have zero objects, is *simple* when `X` is not a zero object and every fully faithful 1-morphism
`f : A ⟶ X` either has a zero object `A` as its source or is an equivalence.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.14
Convention: a subobject of `X` is a class of fully faithful 1-morphisms into `X`; the condition is asked of every fully faithful 1-morphism into `X`, that is, of every representative of every subobject. -/
def IsSimpleObject (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]
    [LocallyPointed B] (X : B) : Prop :=
  ¬IsZeroObject X ∧
    ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f → IsZeroObject A ∨ IsEquivalence f

end CategoryTheory.Bicategory
