/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section
/-! # Duality from a pairing that represents homomorphisms -/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

/-- The transpose `A ⊗ X ⟶ W` of a map `A ⟶ W ⊗ Y` along a pairing `Y ⊗ X ⟶ 𝟙`. -/
def pairingTransposeRight (e : Y ⊗ X ⟶ 𝟙_ C) {A W : C} (f : A ⟶ W ⊗ Y) : A ⊗ X ⟶ W :=
  f ▷ X ≫ (α_ W Y X).hom ≫ W ◁ e ≫ (ρ_ W).hom

/-- A pairing is the evaluation of an exact pairing if transposition from the right is surjective
for the coevaluation and injective for the other zig-zag. -/
theorem exists_exactPairing_of_pairingTransposeRight (e : Y ⊗ X ⟶ 𝟙_ C)
    (surj : Function.Surjective (pairingTransposeRight e (A := 𝟙_ C) (W := X)))
    (inj : Function.Injective (pairingTransposeRight e (A := Y ⊗ 𝟙_ C) (W := 𝟙_ C))) :
    ∃ P : ExactPairing X Y, P.evaluation' = e := by
  obtain ⟨η, hη⟩ := surj (λ_ X).hom
  have h₂ : η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← cancel_mono (ρ_ X).hom]
    simpa [pairingTransposeRight] using hη
  refine ⟨{ coevaluation' := η, evaluation' := e, evaluation_coevaluation' := h₂
            coevaluation_evaluation' := inj ?_ }, rfl⟩
  calc pairingTransposeRight e (Y ◁ η ≫ (α_ Y X Y).inv ≫ e ▷ Y)
      = 𝟙 _ ⊗≫ Y ◁ (η ▷ X) ⊗≫ (e ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 (𝟙_ C) := by
        rw [pairingTransposeRight]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (η ▷ X) ⊗≫ ((Y ⊗ X) ◁ e ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Y ◁ (η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e) ⊗≫ e ▷ 𝟙_ C ⊗≫ 𝟙 (𝟙_ C) := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ ((λ_ X).hom ≫ (ρ_ X).inv) ⊗≫ e ▷ 𝟙_ C ⊗≫ 𝟙 (𝟙_ C) := by rw [h₂]
    _ = pairingTransposeRight e ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
        rw [pairingTransposeRight]; monoidal

end CategoryTheory
