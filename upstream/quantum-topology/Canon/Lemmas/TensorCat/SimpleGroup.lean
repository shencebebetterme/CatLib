/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.CategoryTheory.TensorInverse
public import Canon.Lemmas.TensorCat.VecG.Braided
public import Canon.Lemmas.TensorCat.VecG.Simples
public import Canon.TensorCat.SimpleGroup
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

@[expose] public section
/-! # Groups of simple objects: first properties -/

universe w w' v u u₁ v₁

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace IsGroupOfSimples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {G : Type w} [Group G] {x : G → C}

/-- Each member of a group of simple objects is simple. -/
theorem simple (hx : IsGroupOfSimples x) (g : G) : Simple (x g) :=
  hx.1 g

/-- Two members of a group of simple objects are isomorphic only if their indices agree. -/
theorem eq_of_iso (hx : IsGroupOfSimples x) {g h : G} (e : x g ≅ x h) : g = h := by
  obtain ⟨k, -, hk⟩ := hx.2.1 (x g) (hx.1 g)
  rw [hk g ⟨Iso.refl _⟩, hk h ⟨e⟩]

/-- Every simple object is isomorphic to a member of a group of simple objects. -/
theorem exists_iso (hx : IsGroupOfSimples x) (X : C) (hX : Simple X) :
    ∃ g : G, Nonempty (X ≅ x g) :=
  (hx.2.1 X hX).exists

/-- The tensor product of two members is the member of the product of the indices. -/
theorem tensor_iso (hx : IsGroupOfSimples x) (g h : G) : Nonempty (x g ⊗ x h ≅ x (g * h)) :=
  hx.2.2.1 g h

/-- A finite group whose members list the simple objects once each and turn products into
tensor products is a group of simple objects when the unit object is simple: the simple objects
are then invertible, the member of index `g⁻¹` being inverse to that of index `g`. -/
theorem of_simple_unit [Finite G] (h1 : Simple (𝟙_ C)) (hs : ∀ g : G, Simple (x g))
    (hu : ∀ X : C, Simple X → ∃! g : G, Nonempty (X ≅ x g))
    (ht : ∀ g h : G, Nonempty (x g ⊗ x h ≅ x (g * h))) : IsGroupOfSimples x := by
  refine ⟨hs, hu, ht, fun X hX => ?_, ‹_›⟩
  have huniq : ∀ {a b : G}, (x a ≅ x b) → a = b := fun {a b} e => by
    obtain ⟨c, -, hc⟩ := hu (x a) (hs a)
    rw [hc a ⟨Iso.refl _⟩, hc b ⟨e⟩]
  obtain ⟨e, ⟨i⟩, -⟩ := hu (𝟙_ C) h1
  obtain ⟨j⟩ := ht e e
  have he : e = 1 := mul_eq_right.1
    (huniq (j.symm ≪≫ whiskerRightIso i.symm (x e) ≪≫ λ_ (x e)))
  subst he
  obtain ⟨g, ⟨l⟩, -⟩ := hu X hX
  obtain ⟨a⟩ := ht g g⁻¹
  obtain ⟨b⟩ := ht g⁻¹ g
  exact (exists_exactPairing_isIso_iff X).2
    ⟨x g⁻¹, ⟨whiskerRightIso l _ ≪≫ a ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ i.symm⟩,
      ⟨whiskerLeftIso _ l ≪≫ b ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ i.symm⟩⟩

end IsGroupOfSimples

end TensorCat
