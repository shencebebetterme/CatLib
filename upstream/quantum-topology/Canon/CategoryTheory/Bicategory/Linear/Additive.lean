/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.Linear.Basic
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section
/-! # Additive structure on the 1-morphisms of a bicategory -/

universe w v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-morphism `f : A ⟶ X` of a bicategory is *fully faithful* when, for every object `a`,
composition with `f` is a full and faithful functor from the category of 1-morphisms `a ⟶ A` to
the category of 1-morphisms `a ⟶ X`. -/
def IsFullyFaithful {A X : B} (f : A ⟶ X) : Prop :=
  ∀ a : B, (postcomp a f).Full ∧ (postcomp a f).Faithful

/-- An object `X` of a bicategory is *simple* when it is not a zero object and every fully
faithful 1-morphism `f : A ⟶ X` either has a zero object `A` as its source or is an equivalence,
that is, is isomorphic to the 1-morphism of an adjoint equivalence between `A` and `X`.  Here an
object is a zero object when its category of 1-endomorphisms is equivalent to the category with
one object and one morphism.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.14
Convention: stated for every bicategory: the definition uses neither the linear structure of the source's 2-category nor its zero 1-morphisms. A subobject of `X` is a class of fully faithful 1-morphisms into `X`; the condition is asked of every fully faithful 1-morphism into `X`, that is, of every representative of every subobject. -/
def IsSimple (X : B) : Prop :=
  ¬IsZeroObject X ∧ ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f →
    IsZeroObject A ∨ ∃ e : Bicategory.Equivalence A X, Nonempty (e.hom ≅ f)

variable [∀ a b : B, Preadditive (a ⟶ b)]

variable (B) in
/-- A bicategory with preadditive categories of 1-morphisms is *locally additive* when these
categories have finite biproducts and composition with a 1-morphism, on either side, is additive
on 2-morphisms. -/
class IsLocallyAdditive : Prop where
  homBiproducts (a b : B) : HasFiniteBiproducts (a ⟶ b)
  whiskerLeft_add {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  add_whiskerRight {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h

attribute [instance] IsLocallyAdditive.homBiproducts

variable (B) in
/-- A bicategory with preadditive categories of 1-morphisms is *locally semisimple* when it is
locally additive and each of its categories of 1-morphisms is a semisimple category.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.14
Convention: stated for a bicategory with preadditive categories of 1-morphisms, with no ground field; the additivity of composition, which holds in a linear 2-category, is part of the condition. -/
class IsLocallySemisimple : Prop extends IsLocallyAdditive B where
  isSemisimpleCategory (a b : B) : IsSemisimpleCategory (a ⟶ b)

end CategoryTheory.Bicategory
