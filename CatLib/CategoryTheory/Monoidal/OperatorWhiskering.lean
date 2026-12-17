/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:05:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorDuality
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Whiskering operators and coactions

A coaction `l : U ⟶ U ⊗ X` acts on the first factor of `U ⊗ W` by
moving the new parameter past `W`. Naturality in `W` gives exchange
with every operator and coaction on the second factor. The braid relation
retains symmetry of two inserted parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorDuality
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {U W X Y Z : C}

/-- Apply the operator on `W` while passing `U` through unchanged. -/
def actRight (U : C) (a : W ⊗ X ⟶ W) : (U ⊗ W) ⊗ X ⟶ U ⊗ W :=
  (α_ U W X).hom ≫ U ◁ a

/-- Apply the coaction on `W` while passing `U` through unchanged. -/
def coactRight (U : C) (c : W ⟶ W ⊗ X) : U ⊗ W ⟶ (U ⊗ W) ⊗ X :=
  U ◁ c ≫ (α_ U W X).inv

variable [SymmetricCategory C]

/-- The three swaps on the right satisfy the colored braid relation. -/
theorem swap_braid (U X Y Z : C) :
    swap (U ⊗ X) Y Z ≫ swap U X Z ▷ Y ≫ swap (U ⊗ Z) X Y =
      swap U X Y ▷ Z ≫ swap (U ⊗ Y) X Z ≫ swap U Y Z ▷ X := by
  let a := (α_ (U ⊗ X) Y Z).hom ≫ (α_ U X (Y ⊗ Z)).hom
  let b := (α_ U Z (Y ⊗ X)).inv ≫ (α_ (U ⊗ Z) Y X).inv
  have h := congrArg (fun f => a ≫ U ◁ f ≫ b) (yang_baxter X Y Z).symm
  dsimp [a, b] at h
  unfold swap
  convert h using 1 <;> monoidal

/-- Apply the coaction to `U` and move the parameter to the far right. -/
def coactLeft (l : U ⟶ U ⊗ X) (W : C) : U ⊗ W ⟶ (U ⊗ W) ⊗ X :=
  l ▷ W ≫ swap U X W

@[reassoc] theorem coactLeft_natural (l : U ⟶ U ⊗ X) (f : W ⟶ Z) :
    U ◁ f ≫ coactLeft l Z = coactLeft l W ≫ (U ◁ f) ▷ X := by
  rw [coactLeft, coactLeft, whisker_exchange_assoc, swap_right, Category.assoc]

@[reassoc] theorem coactLeft_tensor (l : U ⟶ U ⊗ X) (W Y : C) :
    (α_ U W Y).hom ≫ coactLeft l (W ⊗ Y) =
      coactLeft l W ▷ Y ≫ swap (U ⊗ W) X Y ≫ (α_ U W Y).hom ▷ X := by
  rw [coactLeft, coactLeft, ← associator_naturality_left_assoc, swap_tensor_right,
    comp_whiskerRight, Category.assoc]

/-- Operators on the second factor and coactions on the first factor commute. -/
@[reassoc] theorem actRight_coactLeft (l : U ⟶ U ⊗ X) (a : W ⊗ Y ⟶ W) :
    actRight U a ≫ coactLeft l W =
      coactLeft l W ▷ Y ≫ swap (U ⊗ W) X Y ≫ actRight U a ▷ X := by
  rw [actRight, Category.assoc, coactLeft_natural, coactLeft_tensor_assoc, comp_whiskerRight]

/-- Coactions on separate factors commute after exchanging their parameters. -/
@[reassoc] theorem coactRight_coactLeft (l : U ⟶ U ⊗ X) (c : W ⟶ W ⊗ Y) :
    coactRight U c ≫ coactLeft l W ▷ Y ≫ swap (U ⊗ W) X Y =
      coactLeft l W ≫ coactRight U c ▷ X := by
  apply (cancel_mono ((α_ U W Y).hom ▷ X)).mp
  rw [coactRight, comp_whiskerRight]
  simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, Category.comp_id]
  rw [← coactLeft_tensor, Iso.inv_hom_id_assoc, coactLeft_natural]

/-- Whiskering preserves symmetry of the iterated coaction. -/
theorem coactLeft_symmetric (l : U ⟶ U ⊗ X)
    (hl : l ≫ l ▷ X ≫ rightSwap X U = l ≫ l ▷ X) (W : C) :
    coactLeft l W ≫ coactLeft l W ▷ X ≫ swap (U ⊗ W) X X =
      coactLeft l W ≫ coactLeft l W ▷ X := by
  change l ≫ l ▷ X ≫ swap U X X = l ≫ l ▷ X at hl
  simp only [coactLeft, comp_whiskerRight, Category.assoc]
  rw [← swap_naturality_assoc l X W, swap_braid, ← swap_naturality_assoc l X W]
  have h := congrArg (fun f => f ▷ W ≫ swap (U ⊗ X) X W ≫ swap U X W ▷ X) hl
  simpa only [comp_whiskerRight, Category.assoc] using h

end CatLib.OperatorDuality
