/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:29:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.BraidedTensorPairing

/-! # Evaluating the two crossed pairings with explicit associators -/

@[expose] public section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

set_option maxHeartbeats 1000000 in
theorem braided_tensorPairing_explicit {A B D E : C} (p : E ⊗ A ⟶ 𝟙_ C) (q : D ⊗ B ⟶ 𝟙_ C) :
    (doubleBraiding A B).hom ▷ (D ⊗ E) ≫ (β_ (A ⊗ B) (D ⊗ E)).hom ≫ tensorPairing p q =
    (α_ A B (D ⊗ E)).hom ≫ A ◁ (α_ B D E).inv ≫ (α_ A (B ⊗ D) E).inv ≫
      (A ◁ ((β_ B D).hom ≫ q)) ▷ E ≫ (ρ_ A).hom ▷ E ≫ (β_ A E).hom ≫ p := by
  rw [braided_tensorPairing]
  monoidal

end CatLib.FusionCenter
