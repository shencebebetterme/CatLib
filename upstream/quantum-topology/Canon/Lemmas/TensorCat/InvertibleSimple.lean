/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Tensoring with an invertible object: it preserves dimensions of spaces of morphisms, hence
simple objects of a semisimple multitensor category.
-/
public import Canon.Lemmas.TensorCat.FusionMultiplicity
public import Canon.TensorCat.Invertible

@[expose] public section
/-! # Tensor products with invertible objects -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If `(X, Y)` is an exact pairing whose evaluation is an isomorphism, tensoring on the left
with `X` preserves the dimensions of the spaces of morphisms. -/
theorem finrank_tensorLeft_hom (X Y : C) [ExactPairing X Y] [IsIso (ε_ X Y)] (Z W : C) :
    finrank k (X ⊗ Z ⟶ X ⊗ W) = finrank k (Z ⟶ W) := by
  rw [← (Semisimple.tensorLeftHomLinearEquiv (k := k) (X ⊗ Z) X Y W).finrank_eq]
  exact (Linear.homCongr k ((α_ Y X Z).symm ≪≫ whiskerRightIso (asIso (ε_ X Y)) Z ≪≫ λ_ Z)
    (Iso.refl W)).finrank_eq

end Linear

section Multitensor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k in
/-- In a semisimple multitensor category over an algebraically closed field, the tensor product
`X ⊗ Z` of an invertible object `X` with a simple object `Z` is simple. -/
theorem IsInvertible.simple_tensor_left {X : C} (hX : IsInvertible X) (Z : C) [Simple Z] :
    Simple (X ⊗ Z) := by
  obtain ⟨Y, _, _, _⟩ := hX
  refine simple_of_finrank_end_eq_one k (X ⊗ Z) ?_
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [finrank_tensorLeft_hom k X Y, finrank_endomorphism_simple_eq_one k Z]

end Multitensor

end TensorCat
