/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:14:56 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Coaction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Descent equations forced by the center hexagon
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (P : Center (Modules A)) {X Y : C} {M N : Modules A}

@[reassoc] theorem coaction_test (X : C) :
    coaction P ▷ X ≫ (α_ A P.1.X X).hom ≫ A ◁ test P X =
      test P X ≫ A ◁ insertLeft A (X ⊗ P.1.X) := by
  calc
    _ = (ρ_ P.1.X).inv ▷ X ≫
        (test P (𝟙_ C) ▷ X ≫ (α_ A ((𝟙_ C) ⊗ P.1.X) X).hom ≫
          A ◁ (α_ (𝟙_ C) P.1.X X).hom ≫ A ◁ (𝟙_ C) ◁ test P X) ≫
        A ◁ (λ_ (A ⊗ (X ⊗ P.1.X))).hom := by unfold coaction; monoidal
    _ = (ρ_ P.1.X).inv ▷ X ≫ (α_ P.1.X (𝟙_ C) X).hom ≫
        test P ((𝟙_ C) ⊗ X) ≫ A ◁ (λ_ X).hom ▷ P.1.X ≫
        A ◁ insertLeft A (X ⊗ P.1.X) := by rw [test_product]; monoidal
    _ = _ := by rw [← test_natural_assoc]; monoidal

@[reassoc] theorem test_coaction (X : C) :
    test P X ≫ A ◁ X ◁ coaction P =
      test P X ≫ A ◁ X ◁ insertLeft A P.1.X := by
  calc
    _ = (ρ_ (P.1.X ⊗ X)).inv ≫
        (test P X ▷ (𝟙_ C) ≫ (α_ A (X ⊗ P.1.X) (𝟙_ C)).hom ≫
          A ◁ (α_ X P.1.X (𝟙_ C)).hom ≫ A ◁ X ◁ test P (𝟙_ C)) ≫
        A ◁ X ◁ A ◁ (λ_ P.1.X).hom := by unfold coaction; monoidal
    _ = (ρ_ (P.1.X ⊗ X)).inv ≫ (α_ P.1.X X (𝟙_ C)).hom ≫
        test P (X ⊗ 𝟙_ C) ≫ A ◁ (ρ_ X).hom ▷ P.1.X ≫
        A ◁ X ◁ insertLeft A P.1.X := by rw [test_product]; unfold insertLeft; monoidal
    _ = _ := by rw [← test_natural_assoc]; monoidal

@[reassoc] theorem coassociativity :
    coaction P ≫ A ◁ coaction P =
      coaction P ≫ A ◁ insertLeft A P.1.X := by
  calc
    _ = (ρ_ P.1.X).inv ≫ (test P (𝟙_ C) ≫ A ◁ (𝟙_ C) ◁ coaction P) ≫
        A ◁ (λ_ (A ⊗ P.1.X)).hom := by
          conv_lhs => lhs; unfold coaction
          monoidal
    _ = _ := by
      rw [test_coaction]
      conv_rhs => lhs; unfold coaction
      monoidal

end CatLib.BimoduleCenter
