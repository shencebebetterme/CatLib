/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.Models.GradedVec.Scalar.Braided.Laws
public import CatLib.Models.GradedVec.Scalar.Simples
public import CatLib.TensorCategory.SimpleGroup
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

@[expose] public section
/-! # Groups of simple objects: first properties -/

universe w w' v u u₁ v₁

namespace CatLib.TensorCategory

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

/-- A category with a group of simple objects is pointed: every simple object is invertible. -/
theorem isPointed (hx : IsGroupOfSimples x) : CatLib.IsPointedTensorCategory (C := C) :=
  hx.2.2.2.1

/-- In a category with a group of simple objects the unit object is simple: it is isomorphic to
the invertible idempotent member of index `1`. -/
theorem simple_unit (hx : IsGroupOfSimples x) : Simple (𝟙_ C) := by
  have hs := hx.simple 1
  obtain ⟨m⟩ := hx.tensor_iso 1 1
  obtain ⟨Y, ⟨a⟩, ⟨b⟩⟩ := (hx.isPointed (x 1) hs)
  exact Simple.of_iso (show 𝟙_ C ≅ x 1 from a.symm ≪≫ whiskerRightIso
    ((eqToIso (by rw [mul_one]) : x 1 ≅ x (1 * 1)) ≪≫ m.symm) Y ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ a ≪≫ ρ_ _)

/-- The unit object, when simple, is the member of index `1`. -/
theorem unit_iso (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) : Nonempty (x 1 ≅ 𝟙_ C) := by
  obtain ⟨e, ⟨i⟩⟩ := hx.exists_iso (𝟙_ C) h1
  obtain ⟨j⟩ := hx.tensor_iso e e
  have he : e * e = e :=
    hx.eq_of_iso (j.symm ≪≫ whiskerRightIso i.symm (x e) ≪≫ λ_ (x e))
  have : e = 1 := by simpa using he
  exact ⟨(this ▸ i).symm⟩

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
  exact ⟨x g⁻¹, ⟨whiskerRightIso l _ ≪≫ a ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ i.symm⟩,
      ⟨whiskerLeftIso _ l ≪≫ b ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ i.symm⟩⟩

end IsGroupOfSimples

namespace VecG

open groupCohomology

section Braided

variable {k : Type u₁} [Field k] {G : Type v₁} [CommGroup G] (ζ : AbelianThreeCocycle.cocycles G kˣ)

/-- The braiding of the one-dimensional object `δ_g` with itself is the scalar `c g g`. -/
theorem braiding_single_self (g : G) :
    (β_ (single k (AbelianThreeCocycle.associator ζ) g)
      (single k (AbelianThreeCocycle.associator ζ) g)).hom =
      (ζ.1.2 g g : k) • 𝟙 _ := by
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_braiding_hom, ite_eq_left rfl, mat_smul_apply, mat_id_apply_self, mul_one]

/-- The braiding with itself of an object isomorphic to the one-dimensional object `δ_g` is
the scalar `c g g`. -/
theorem braiding_self_of_iso_single {X : VecG k (AbelianThreeCocycle.associator ζ)} {g : G}
    (e : X ≅ single k (AbelianThreeCocycle.associator ζ) g) :
    (β_ X X).hom = (ζ.1.2 g g : k) • 𝟙 (X ⊗ X) := by
  have h := BraidedCategory.braiding_naturality e.hom e.hom
  have h2 : (β_ X X).hom = (e.hom ⊗ₘ e.hom) ≫ (β_ _ _).hom ≫ (e.inv ⊗ₘ e.inv) := by
    rw [reassoc_of% h, tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id,
      Category.comp_id]
  rw [h2, braiding_single_self, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id]

end Braided

end VecG

end CatLib.TensorCategory
