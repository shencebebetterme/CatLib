/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:07:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Universal

/-! # Interchange of rectangular arrays of crossings -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {A B R S M N X Y U V W Z : C}

def horizontal (f : X ⊗ M ⟶ R ⊗ U) (g : Y ⊗ A ⟶ M ⊗ V) :
    (X ⊗ Y) ⊗ A ⟶ R ⊗ U ⊗ V :=
  (α_ _ _ _).hom ≫ X ◁ g ≫ (α_ _ _ _).inv ≫ f ▷ V ≫ (α_ _ _ _).hom

def vertical (f : X ⊗ A ⟶ R ⊗ U) (g : U ⊗ B ⟶ S ⊗ W) :
    X ⊗ A ⊗ B ⟶ (R ⊗ S) ⊗ W :=
  (α_ _ _ _).inv ≫ f ▷ B ≫ (α_ _ _ _).hom ≫ R ◁ g ≫ (α_ _ _ _).inv

set_option maxHeartbeats 700000 in
theorem interchange (f : X ⊗ M ⟶ R ⊗ U) (h : U ⊗ N ⟶ S ⊗ W)
    (g : Y ⊗ A ⟶ M ⊗ V) (j : V ⊗ B ⟶ N ⊗ Z) :
    horizontal (vertical f h) (vertical g j) = vertical (horizontal f g) (horizontal h j) := by
  let a := (α_ (X ⊗ Y) A B).inv ≫ (α_ X Y A).hom ▷ B ≫ (X ◁ g) ▷ B ≫
    (α_ X M V).inv ▷ B ≫ (α_ (X ⊗ M) V B).hom
  let b := (α_ R U (N ⊗ Z)).hom ≫ R ◁ (α_ U N Z).inv ≫ R ◁ h ▷ Z ≫
    R ◁ (α_ S W Z).hom ≫ (α_ R S (W ⊗ Z)).inv
  calc
    _ = a ≫ (X ⊗ M) ◁ j ≫ f ▷ (N ⊗ Z) ≫ b := by dsimp only [a,b,horizontal,vertical]; monoidal
    _ = _ := by rw [whisker_exchange_assoc]; dsimp only [a,b,horizontal,vertical]; monoidal

theorem horizontal_slide {L : C} (a : M ⟶ L) (f : X ⊗ M ⟶ R ⊗ U)
    (h : X ⊗ L ⟶ S ⊗ U) (g : Y ⊗ A ⟶ M ⊗ V) (b : R ⟶ S)
    (e : f ≫ b ▷ U = X ◁ a ≫ h) :
    horizontal f g ≫ b ▷ (U ⊗ V) = horizontal h (g ≫ a ▷ V) := by
  unfold horizontal
  rw [assoc,assoc,assoc,assoc,← associator_naturality_left,← comp_whiskerRight_assoc,e,
    comp_whiskerRight,whiskerLeft_comp,assoc,assoc,associator_inv_naturality_middle_assoc]

theorem horizontal_close {L : C} (f : X ⊗ M ⟶ R ⊗ U) (g : Y ⊗ A ⟶ M ⊗ V) (b : R ⟶ L) :
    horizontal f g ≫ b ▷ (U ⊗ V) = horizontal (f ≫ b ▷ U) g := by
  unfold horizontal
  monoidal

theorem vertical_close {L K : C} (f : X ⊗ A ⟶ R ⊗ U) (g : U ⊗ B ⟶ S ⊗ W)
    (a : R ⟶ L) (b : S ⟶ K) :
    vertical f g ≫ (a ⊗ₘ b) ▷ W = vertical (f ≫ a ▷ U) (g ≫ b ▷ W) := by
  unfold vertical
  rw [tensorHom_def',comp_whiskerRight,assoc,assoc,assoc,assoc,
    ← associator_inv_naturality_middle_assoc,← associator_inv_naturality_left]
  simp only [comp_whiskerRight,whiskerLeft_comp,assoc]
  rw [associator_naturality_left_assoc,← whisker_exchange_assoc,← whisker_exchange_assoc]

end Centralizer
end CatLib.HopfDouble
