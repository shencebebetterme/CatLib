/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:16:01 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PartialTrace
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Closing one strand of the monodromy of a tensor product -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {Y D U W : C} (cup : 𝟙_ C ⟶ D ⊗ Y) (cap : D ⊗ Y ⟶ 𝟙_ C)

theorem partialTraceLeft_comp_sides (a : U ⟶ W) (b : W ⟶ U) (f : Y ⊗ W ⟶ Y ⊗ W) :
    partialTraceLeft cup cap (Y ◁ a ≫ f ≫ Y ◁ b) = a ≫ partialTraceLeft cup cap f ≫ b := by
  dsimp only [partialTraceLeft]
  calc _ = 𝟙 U ⊗≫ (cup ▷ U ≫ (D ⊗ Y) ◁ a) ⊗≫ D ◁ f ⊗≫
        ((D ⊗ Y) ◁ b ≫ cap ▷ U) ⊗≫ 𝟙 U := by monoidal
       _ = _ := by
         rw [← whisker_exchange cup a, whisker_exchange cap b]
         monoidal

theorem partialTraceLeft_whiskerRight (Z : C) (f : Y ⊗ U ⟶ Y ⊗ U) :
    partialTraceLeft cup cap ((α_ Y U Z).inv ≫ f ▷ Z ≫ (α_ Y U Z).hom) =
      partialTraceLeft cup cap f ▷ Z := by
  dsimp only [partialTraceLeft]
  monoidal

variable [BraidedCategory C]
/-- Expand the hexagons, close the Y-strand, and leave both U-crossings open. -/
theorem partialTraceLeft_monodromy_tensor (V : C) :
    partialTraceLeft cup cap ((α_ Y U V).inv ≫ (doubleBraiding (Y ⊗ U) V).hom ≫ (α_ Y U V).hom) =
      (β_ U V).hom ≫ partialTraceLeft cup cap (doubleBraiding Y V).hom ▷ U ≫ (β_ V U).hom := by
  rw [← partialTraceLeft_whiskerRight cup cap U (doubleBraiding Y V).hom,
    ← partialTraceLeft_comp_sides]
  apply congrArg (partialTraceLeft cup cap)
  dsimp only [doubleBraiding, Iso.trans_hom]
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  monoidal

end CatLib.FusionCenter
