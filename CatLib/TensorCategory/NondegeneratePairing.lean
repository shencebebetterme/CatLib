/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Non-degenerate pairings and the transpose.
-/
public import CatLib.TensorCategory.CoendPairing.Laws
public import CatLib.TensorCategory.CoendHopfPairing

@[expose] public section
/-! # The transpose of a pairing of an object with itself -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The transpose of a pairing gives the pairing back through the evaluation. -/
theorem pairingTranspose_whiskerRight_comp_evaluation {F : C} [HasRightDual F]
    (ω : F ⊗ F ⟶ 𝟙_ C) : pairingTranspose ω ▷ F ≫ ε_ F (Fᘁ : C) = ω := by
  apply (tensorRightHomEquiv F F (Fᘁ : C) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [pairingTranspose, tensorRightHomEquiv]

variable {F : C} {ω : F ⊗ F ⟶ 𝟙_ C}

end CatLib.TensorCategory
