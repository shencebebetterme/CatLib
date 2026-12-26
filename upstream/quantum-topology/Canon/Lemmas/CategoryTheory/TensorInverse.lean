/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Objects with a tensor inverse: exact pairings with invertible evaluation and coevaluation.
-/
public import Canon.Lemmas.CategoryTheory.MonoidalDual
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Simple

@[expose] public section
/-! # Tensor inverses in a monoidal category -/

namespace CategoryTheory

open MonoidalCategory

universe v u v₂ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ExactPairing

/-- Isomorphisms `𝟙_ C ≅ X ⊗ Y` and `Y ⊗ X ≅ 𝟙_ C` can be improved to an exact pairing of `X`
with `Y`: its coevaluation is the first isomorphism, and its evaluation is an isomorphism
(the second one, corrected so that the zigzag identities hold). -/
theorem exists_of_tensorIso {X Y : C} (η : 𝟙_ C ≅ X ⊗ Y) (ε : Y ⊗ X ≅ 𝟙_ C) :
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

end ExactPairing

/-- An object has a right dual with invertible evaluation and coevaluation exactly when it
has a two-sided inverse for the tensor product, up to isomorphism. -/
theorem exists_exactPairing_isIso_iff (X : C) :
    (∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y)) ↔
      ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  constructor
  · rintro ⟨Y, p, hε, hη⟩
    exact ⟨Y, ⟨(asIso (η_ X Y)).symm⟩, ⟨asIso (ε_ X Y)⟩⟩
  · rintro ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩
    obtain ⟨p, hp, hε⟩ := ExactPairing.exists_of_tensorIso e₁.symm e₂
    refine ⟨Y, p, hε, ?_⟩
    change IsIso p.coevaluation'
    rw [hp]
    infer_instance

section TensorInverse

/-- Tensor inverses multiply in the opposite order: if `X ⊗ Y ≅ 𝟙_ C` and `X' ⊗ Y' ≅ 𝟙_ C`
then `(X ⊗ X') ⊗ (Y' ⊗ Y) ≅ 𝟙_ C`. -/
def tensorIsoUnitTensor {X Y X' Y' : C} (e : X ⊗ Y ≅ 𝟙_ C) (e' : X' ⊗ Y' ≅ 𝟙_ C) :
    (X ⊗ X') ⊗ (Y' ⊗ Y) ≅ 𝟙_ C :=
  α_ X X' (Y' ⊗ Y) ≪≫ whiskerLeftIso X ((α_ X' Y' Y).symm ≪≫ whiskerRightIso e' Y ≪≫ λ_ Y) ≪≫ e

/-- A tensor inverse of `X` is a tensor inverse of every object isomorphic to `X`. -/
def tensorIsoUnitOfIso {X X' Y : C} (i : X' ≅ X) (e : X ⊗ Y ≅ 𝟙_ C) : X' ⊗ Y ≅ 𝟙_ C :=
  whiskerRightIso i Y ≪≫ e

/-- A tensor inverse of `X` on the left is one of every object isomorphic to `X`. -/
def tensorIsoUnitOfIso' {X X' Y : C} (i : X' ≅ X) (e : Y ⊗ X ≅ 𝟙_ C) : Y ⊗ X' ≅ 𝟙_ C :=
  whiskerLeftIso Y i ≪≫ e

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

end TensorInverse

section TensorLeft

/-- Tensoring on the left with an object that has a two-sided tensor inverse is an
equivalence of categories. -/
theorem isEquivalence_tensorLeft_of_tensorIso {X Y : C} (e₁ : X ⊗ Y ≅ 𝟙_ C)
    (e₂ : Y ⊗ X ≅ 𝟙_ C) : (tensorLeft X).IsEquivalence :=
  Functor.IsEquivalence.mk' (tensorLeft Y)
    ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso e₂.symm ≪≫ tensorLeftTensor Y X)
    ((tensorLeftTensor X Y).symm ≪≫ (tensoringLeft C).mapIso e₁ ≪≫ leftUnitorNatIso C)

/-- In a monoidal category with zero morphisms whose unit object is simple, every object
with a two-sided tensor inverse is simple. -/
theorem simple_of_tensorIso_unit [Limits.HasZeroMorphisms C] [Simple (𝟙_ C)] {X Y : C}
    (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) : Simple X := by
  have : (tensorLeft Y).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso e₂ e₁
  have : Simple ((tensorLeft Y).obj X) := Simple.of_iso e₂
  exact (simple_obj_iff (tensorLeft Y) X).1 inferInstance

end TensorLeft

end CategoryTheory
