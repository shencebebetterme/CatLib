/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simple objects of a bicategory: invariance under equivalence, and the identity 1-morphism of a
simple object of an additive 2-category.
-/
public import CatLib.CategoryTheory.Bicategory.DirectSum.Whiskering
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ZeroObject

@[expose] public section
/-! # Zero objects and simple objects of a bicategory -/

namespace CategoryTheory.Bicategory

open Limits

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- An object of a bicategory that is not a zero object has a 1-endomorphism that is not a zero
object of the category of 1-endomorphisms. -/
theorem exists_not_isZero_of_not_isZeroObject {z : B} (h : ¬IsZeroObject z) :
    ∃ f : z ⟶ z, ¬IsZero f := by
  by_contra h'
  exact h (isZeroObject_of_forall_isZero fun f => by_contra fun hf => h' ⟨f, hf⟩)

/-- The source and the target of an equivalence have equivalent categories of 1-endomorphisms:
a 1-endomorphism `h` of the source of `f` goes to `g ≫ h ≫ f`, for `g` a quasi-inverse of
`f`. -/
theorem IsEquivalence.nonempty_endEquivalence {x y : B} {f : x ⟶ y} (h : IsEquivalence f) :
    Nonempty ((x ⟶ x) ≌ (y ⟶ y)) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let E₁ : (x ⟶ x) ≌ (x ⟶ y) := CategoryTheory.Equivalence.mk (postcomp x f) (postcomp x g)
    ((rightUnitorNatIso x x).symm ≪≫ (postcomposing x x x).mapIso η ≪≫
      (associatorNatIsoLeft x f g).symm)
    (associatorNatIsoLeft x g f ≪≫ (postcomposing x y y).mapIso ε ≪≫ rightUnitorNatIso x y)
  let E₂ : (x ⟶ y) ≌ (y ⟶ y) := CategoryTheory.Equivalence.mk (precomp y g) (precomp y f)
    ((leftUnitorNatIso x y).symm ≪≫ (precomposing x x y).mapIso η ≪≫
      associatorNatIsoRight f g y)
    ((associatorNatIsoRight g f y).symm ≪≫ (precomposing y y y).mapIso ε ≪≫
      leftUnitorNatIso y y)
  exact ⟨E₁.trans E₂⟩

/-- Equivalent objects of a bicategory are zero objects together. -/
theorem isZeroObject_iff_of_equivalent {x y : B} (h : Equivalent B x y) :
    IsZeroObject x ↔ IsZeroObject y := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨E⟩ := hf.nonempty_endEquivalence
  exact ⟨fun ⟨e⟩ => ⟨E.symm.trans e⟩, fun ⟨e⟩ => ⟨E.trans e⟩⟩

/-- An object of a bicategory is simple exactly when it is not a zero object and every fully
faithful 1-morphism into it has a zero object as its source or is an equivalence, in the sense
that it has a quasi-inverse. -/
theorem isSimple_iff_isEquivalence (X : B) :
    IsSimple X ↔ ¬IsZeroObject X ∧
      ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f → IsZeroObject A ∨ IsEquivalence f := by
  simp only [IsSimple, isEquivalence_iff_exists_equivalence]

/-- An object equivalent to a simple object of a bicategory is simple. -/
theorem IsSimple.of_equivalent {X Y : B} (hX : IsSimple X) (h : Equivalent B X Y) :
    IsSimple Y := by
  rw [isSimple_iff_isEquivalence] at hX ⊢
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg, -, ⟨ε⟩⟩ := he.exists_inverse
  refine ⟨fun hY => hX.1 ((isZeroObject_iff_of_equivalent ⟨e, he⟩).2 hY), fun A f hf => ?_⟩
  rcases hX.2 A (f ≫ g) (hf.comp hg.isFullyFaithful) with hA | hfg
  · exact Or.inl hA
  · exact Or.inr ((hfg.comp he).of_iso (α_ f g e ≪≫ whiskerLeftIso f ε ≪≫ ρ_ f))

end General

section Additive

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [IsLocallyAdditive B]

/-- In an additive 2-category, an object is a zero object exactly when its identity 1-morphism
is a zero object of its category of 1-endomorphisms. -/
theorem IsLocallyAdditive.isZeroObject_iff_isZero_id (z : B) :
    IsZeroObject z ↔ IsZero (𝟙 z) :=
  ⟨fun h => h.isZero _, fun h => isZeroObject_of_forall_isZero fun f =>
    (isZero_comp_right_of_add CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add f h).of_iso (ρ_ f).symm⟩

end Additive

end CategoryTheory.Bicategory
