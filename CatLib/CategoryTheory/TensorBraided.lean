/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The pointwise tensor product of two braided functors to a symmetric monoidal category.
-/
public import CatLib.TensorCategory.ProdBraided.Laws

@[expose] public section
/-! # The pointwise tensor product of braided functors -/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

/-- In a symmetric monoidal category the interchange of the middle factors commutes with the
braidings: exchanging `X₁` with `Y₁` and `X₂` with `Y₂` after the interchange is the interchange
after exchanging `X₁ ⊗ X₂` with `Y₁ ⊗ Y₂`. -/
@[reassoc]
theorem MonoidalCategory.tensorμ_braiding (X₁ X₂ Y₁ Y₂ : D) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
      (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ :=
  (CatLib.TensorCategory.tensorμ_comp_braiding_iff X₁ X₂ Y₁ Y₂).2
    (by rw [SymmetricCategory.symmetry, id_whiskerRight, MonoidalCategory.whiskerLeft_id])

end CategoryTheory
