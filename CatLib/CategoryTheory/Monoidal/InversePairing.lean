/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.End

/-! # Duality data for tensor inverses

An inverse in the monoid of isomorphism classes can be equipped with an
exact pairing, even if the category is not rigid. Adjointification in the
one-object bicategory preserves the prescribed coevaluation.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Isomorphisms `𝟙_ C ≅ X ⊗ Y` and `Y ⊗ X ≅ 𝟙_ C` can be improved to an exact pairing of `X`
with `Y`: its coevaluation is the first isomorphism, and its evaluation is an isomorphism
(the second one, corrected so that the zigzag identities hold). -/
theorem exactPairing_of_tensorIso {X Y : C} (η : 𝟙_ C ≅ X ⊗ Y) (ε : Y ⊗ X ≅ 𝟙_ C) :
    ∃ p : ExactPairing X Y, p.coevaluation' = η.hom ∧ IsIso p.evaluation' := by
  let a : MonoidalSingleObj C := MonoidalSingleObj.star C
  let f : a ⟶ a := X
  let g : a ⟶ a := Y
  let η' : 𝟙 a ≅ f ≫ g := η
  let ε' : g ≫ f ≅ 𝟙 a := ε
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η' ε'
  have h1 := e.left_triangle_hom
  have h2 := e.right_triangle_hom
  simp only [Bicategory.rightZigzag, Bicategory.leftZigzag, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom,
    Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id, Iso.symm_hom] at h1 h2
  exact ⟨⟨η.hom, e.counit.hom, h2, h1⟩, rfl, e.counit.isIso_hom⟩

/-- An inverse of `X` is a right dual of `X` with both structure maps invertible. -/
theorem IsTensorInvertible.exists_exactPairing {X : C} (h : IsTensorInvertible X) :
    ∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := h
  obtain ⟨p, hp, he⟩ := exactPairing_of_tensorIso e.symm e'
  refine ⟨Y, p, he, ?_⟩
  change IsIso p.coevaluation'
  rw [hp]
  infer_instance

theorem isTensorInvertible_iff_exists_exactPairing (X : C) :
    IsTensorInvertible X ↔ ∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y) :=
  ⟨IsTensorInvertible.exists_exactPairing, fun ⟨Y, _, _, _⟩ => isTensorInvertible_of_pairing X Y⟩

theorem IsTensorInvertible.whiskerLeft_injective {X A B : C} (h : IsTensorInvertible X)
    {f g : A ⟶ B} (hfg : X ◁ f = X ◁ g) : f = g := by
  have := h.isEquivalence_tensorLeft
  exact (tensorLeft X).map_injective hfg

theorem IsTensorInvertible.exists_whiskerLeft_eq {X A B : C} (h : IsTensorInvertible X)
    (f : X ⊗ A ⟶ X ⊗ B) : ∃ g : A ⟶ B, X ◁ g = f := by
  have := h.isEquivalence_tensorLeft
  exact (tensorLeft X).map_surjective f

/-- An object can be cancelled on the left if it is invertible. -/
theorem IsTensorInvertible.nonempty_iso_of_tensor_iso {X A B : C} (h : IsTensorInvertible X)
    (e : X ⊗ A ≅ X ⊗ B) : Nonempty (A ≅ B) := by
  have := h.isEquivalence_tensorLeft
  exact ⟨(tensorLeft X).preimageIso e⟩

/-- The tensor product of an invertible object with a simple object is simple. -/
theorem IsTensorInvertible.simple_tensor [HasZeroMorphisms C] {X : C} (h : IsTensorInvertible X)
    (Y : C) [Simple Y] : Simple (X ⊗ Y) := by
  have := h.isEquivalence_tensorLeft
  exact simple_obj (tensorLeft X) Y

/-- The tensor product of a simple object with an invertible one is simple. -/
theorem IsTensorInvertible.simple_tensor_right [HasZeroMorphisms C] {X : C}
    (h : IsTensorInvertible X) (Y : C) [Simple Y] : Simple (Y ⊗ X) := by
  have := h.isEquivalence_tensorRight
  exact simple_obj (tensorRight X) Y

end CatLib
