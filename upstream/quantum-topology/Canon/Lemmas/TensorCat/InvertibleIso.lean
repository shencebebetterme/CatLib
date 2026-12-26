/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Invertible objects of a monoidal category: objects isomorphic to them, the unit object, tensor
products, left duals, images under monoidal functors; a zero object is not invertible.
-/
public import Canon.Lemmas.CategoryTheory.TensorInverse
public import Canon.TensorCat.Invertible
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
/-! # Operations on invertible objects -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u v₂ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object with a two-sided inverse for the tensor product is invertible. -/
theorem IsInvertible.of_tensorIso {X Y : C} (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    IsInvertible X :=
  (exists_exactPairing_isIso_iff X).2 ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩

/-- An object isomorphic to an invertible object is invertible. -/
theorem IsInvertible.of_iso {X X' : C} (h : IsInvertible X) (i : X ≅ X') :
    IsInvertible X' := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff X).1 h
  exact IsInvertible.of_tensorIso (tensorIsoUnitOfIso i.symm e₁) (tensorIsoUnitOfIso' i.symm e₂)

/-- The unit object is invertible. -/
theorem IsInvertible.unit : IsInvertible (𝟙_ C) :=
  IsInvertible.of_tensorIso (λ_ (𝟙_ C)) (λ_ (𝟙_ C))

/-- The tensor product of two invertible objects is invertible. -/
theorem IsInvertible.tensor {X X' : C} (h : IsInvertible X) (h' : IsInvertible X') :
    IsInvertible (X ⊗ X') := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff X).1 h
  obtain ⟨Y', ⟨e₁'⟩, ⟨e₂'⟩⟩ := (exists_exactPairing_isIso_iff X').1 h'
  exact IsInvertible.of_tensorIso (tensorIsoUnitTensor e₁ e₁') (tensorIsoUnitTensor e₂' e₂)

end TensorCat
