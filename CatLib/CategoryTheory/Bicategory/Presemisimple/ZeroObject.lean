/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Zero objects, equivalences and fully faithful 1-morphisms of a linear 2-category.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.Additive
public import CatLib.CategoryTheory.Bicategory.TwoCore

@[expose] public section
/-! # Zero objects and equivalences in a linear 2-category -/

namespace CategoryTheory.Bicategory

universe w w' v u

section General

variable {B : Type u} [Bicategory.{w', v} B]

/-- Any two parallel 2-morphisms between 1-endomorphisms of a zero object of a bicategory are
equal. -/
theorem IsZeroObject.hom_ext {z : B} (h : IsZeroObject z) {f g : z ⟶ z} (η θ : f ⟶ g) :
    η = θ := by
  obtain ⟨e⟩ := h
  exact e.functor.map_injective (Subsingleton.elim _ _)

/-- Any two 1-endomorphisms of a zero object of a bicategory are isomorphic. -/
theorem IsZeroObject.nonempty_iso {z : B} (h : IsZeroObject z) (f g : z ⟶ z) :
    Nonempty (f ≅ g) := by
  obtain ⟨e⟩ := h
  exact ⟨e.functor.preimageIso (eqToIso (Subsingleton.elim _ _))⟩

/-- Every 1-endomorphism of a zero object of a bicategory is a zero object of the category of
1-endomorphisms. -/
theorem IsZeroObject.isZero {z : B} (h : IsZeroObject z) (f : z ⟶ z) : Limits.IsZero f :=
  ⟨fun g => ⟨⟨⟨(h.nonempty_iso f g).some.hom⟩, fun _ => h.hom_ext _ _⟩⟩,
    fun g => ⟨⟨⟨(h.nonempty_iso g f).some.hom⟩, fun _ => h.hom_ext _ _⟩⟩⟩

/-- An object of a bicategory all of whose 1-endomorphisms are zero objects of their category is
a zero object. -/
theorem isZeroObject_of_forall_isZero {z : B} (h : ∀ f : z ⟶ z, Limits.IsZero f) :
    IsZeroObject z := by
  let F : (z ⟶ z) ⥤ Discrete PUnit.{1} := Functor.star _
  have : F.Full := ⟨fun {X Y} _ => ⟨(h X).to_ Y, Subsingleton.elim _ _⟩⟩
  have : F.Faithful := ⟨fun {X Y} {f g} _ => (h X).eq_of_src f g⟩
  have : F.EssSurj := ⟨fun Y => ⟨𝟙 z, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence⟩

/-- The composite of two fully faithful 1-morphisms is fully faithful. -/
theorem IsFullyFaithful.comp {A X Y : B} {f : A ⟶ X} {g : X ⟶ Y} (hf : IsFullyFaithful f)
    (hg : IsFullyFaithful g) : IsFullyFaithful (f ≫ g) := fun a =>
  have e : postcomp a f ⋙ postcomp a g ≅ postcomp a (f ≫ g) := associatorNatIsoLeft a f g
  have := (hf a).1
  have := (hf a).2
  have := (hg a).1
  have := (hg a).2
  ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e⟩

/-- An equivalence is a fully faithful 1-morphism: composition with it is an equivalence of
categories of 1-morphisms. -/
theorem IsEquivalence.isFullyFaithful {A X : B} {f : A ⟶ X} (h : IsEquivalence f) :
    IsFullyFaithful f := fun a => by
  have := h.postcomp a
  exact ⟨inferInstance, inferInstance⟩

end General

end CategoryTheory.Bicategory
