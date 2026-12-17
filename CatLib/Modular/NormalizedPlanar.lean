/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:12:17 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PartialTrace
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic

/-! # Closing opposite strands of an open three-strand diagram -/

@[expose] public section
namespace CatLib.BraidedFusionTrace
open CategoryTheory MonoidalCategory CatLib.FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Closing the left and right strands can be done in either order while
keeping their common middle strand open. -/
theorem partialTrace_middle {X Y Z D E : C}
    (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C)
    (a : 𝟙_ C ⟶ Z ⊗ E) (b : Z ⊗ E ⟶ 𝟙_ C)
    (f : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z)) :
    partialTraceRight a b (partialTraceLeft u v f) =
      partialTraceLeft u v (partialTraceRight a b ((α_ X Y Z).hom ≫ f ≫ (α_ X Y Z).inv)) := by
  calc
    _ = 𝟙 Y ⊗≫ (((𝟙_ C) ⊗ Y) ◁ a ≫ (u ▷ Y) ▷ (Z ⊗ E)) ⊗≫
        (D ◁ f) ▷ E ⊗≫ ((v ▷ Y) ▷ (Z ⊗ E) ≫ ((𝟙_ C) ⊗ Y) ◁ b) ⊗≫ 𝟙 Y := by
      dsimp only [partialTraceRight, partialTraceLeft]
      monoidal
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange (v ▷ Y) b]
      dsimp only [partialTraceRight, partialTraceLeft]
      monoidal

/-- Closing a right strand commutes with composition on the open strand. -/
theorem partialTraceRight_outer {A B Y E : C} (a : 𝟙_ C ⟶ Y ⊗ E) (b : Y ⊗ E ⟶ 𝟙_ C)
    (f : A ⟶ B) (m : B ⊗ Y ⟶ B ⊗ Y) (g : B ⟶ A) :
    partialTraceRight a b (f ▷ Y ≫ m ≫ g ▷ Y) = f ≫ partialTraceRight a b m ≫ g := by
  calc
    _ = 𝟙 A ⊗≫ (A ◁ a ≫ f ▷ (Y ⊗ E)) ⊗≫ m ▷ E ⊗≫
      (g ▷ (Y ⊗ E) ≫ A ◁ b) ⊗≫ 𝟙 A := by dsimp only [partialTraceRight]; monoidal
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange g b]
      dsimp only [partialTraceRight]
      monoidal

theorem partialTraceRight_whiskerLeft {A Z E : C} (a : 𝟙_ C ⟶ Z ⊗ E) (b : Z ⊗ E ⟶ 𝟙_ C)
    (Y : C) (m : A ⊗ Z ⟶ A ⊗ Z) :
    partialTraceRight a b ((α_ Y A Z).hom ≫ Y ◁ m ≫ (α_ Y A Z).inv) =
      Y ◁ partialTraceRight a b m := by
  dsimp only [partialTraceRight]
  monoidal

/-- EGNO (8.72), with the right strand closed. -/
theorem partialTraceRight_monodromy [BraidedCategory C] (X Y Z : C) {E : C}
    (a : 𝟙_ C ⟶ Z ⊗ E) (b : Z ⊗ E ⟶ 𝟙_ C) :
    partialTraceRight a b ((α_ X Y Z).hom ≫ (doubleBraiding X (Y ⊗ Z)).hom ≫ (α_ X Y Z).inv) =
      (β_ X Y).hom ≫ Y ◁ partialTraceRight a b (doubleBraiding X Z).hom ≫ (β_ Y X).hom := by
  have hex : (α_ X Y Z).hom ≫ (doubleBraiding X (Y ⊗ Z)).hom ≫ (α_ X Y Z).inv =
      (β_ X Y).hom ▷ Z ≫ ((α_ Y X Z).hom ≫ Y ◁ (doubleBraiding X Z).hom ≫ (α_ Y X Z).inv) ≫
        (β_ Y X).hom ▷ Z := by
    simp [doubleBraiding, Category.assoc, whiskerLeft_comp]
  rw [hex, partialTraceRight_outer, partialTraceRight_whiskerLeft]

end CatLib.BraidedFusionTrace
