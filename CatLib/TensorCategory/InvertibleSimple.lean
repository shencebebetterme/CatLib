/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Tensoring with an invertible object: it preserves dimensions of spaces of morphisms, hence
simple objects of a semisimple multitensor category.
-/
public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

@[expose] public section
open CatLib
/-! # Dimensions of Hom spaces under one-sided tensor cancellation -/

namespace CatLib.TensorCategory

universe w v u
open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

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

/-- If `(X, Y)` is an exact pairing whose coevaluation is an isomorphism, tensoring on the right
with `X` preserves the dimensions of the spaces of morphisms. -/
theorem finrank_tensorRight_hom (X Y : C) [ExactPairing X Y] [IsIso (η_ X Y)] (Z W : C) :
    finrank k (Z ⊗ X ⟶ W ⊗ X) = finrank k (Z ⟶ W) := by
  rw [(Semisimple.tensorRightHomLinearEquiv (k := k) Z X Y (W ⊗ X)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl Z)
    (α_ W X Y ≪≫ whiskerLeftIso W (asIso (η_ X Y)).symm ≪≫ ρ_ W)).finrank_eq

end Linear

end CatLib.TensorCategory
