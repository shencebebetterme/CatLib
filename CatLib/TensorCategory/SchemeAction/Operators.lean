/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:42:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Coactions
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Evaluations of the two coactions of a comonoidal functor -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.OplaxMonoidal]
local notation "K" => F.obj (𝟙_ C)

def left (x : F.obj (𝟙_ C) ⟶ 𝟙_ D) (X : C) : F.obj X ⟶ F.obj X :=
  l F X ≫ x ▷ F.obj X ≫ (λ_ _).hom

def right (x : F.obj (𝟙_ C) ⟶ 𝟙_ D) (X : C) : F.obj X ⟶ F.obj X :=
  r F X ≫ F.obj X ◁ x ≫ (ρ_ _).hom

@[reassoc] theorem natural (x : F.obj (𝟙_ C) ⟶ 𝟙_ D) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ left F x Y = left F x X ≫ F.map f := by
  rw [left,left,l_nat_assoc,whisker_exchange_assoc,leftUnitor_naturality,assoc,assoc]

theorem counit_left (X : C) : left F (η F) X = 𝟙 _ := by
  rw [left,l,assoc,left_unitality_hom,← F.map_comp,Iso.inv_hom_id,F.map_id]

@[reassoc] theorem left_tensor (x : F.obj (𝟙_ C) ⟶ 𝟙_ D) (X Y : C) :
    left F x (X ⊗ Y) ≫ δ F X Y = δ F X Y ≫ left F x X ▷ F.obj Y := by
  rw [left,left,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    l_tensor_assoc,comp_whiskerRight,comp_whiskerRight]
  monoidal

theorem middle_eval (x : F.obj (𝟙_ C) ⟶ 𝟙_ D) (X Y : C) :
    δ F X Y ≫ right F x X ▷ F.obj Y = δ F X Y ≫ F.obj X ◁ left F x Y := by
  rw [left,right,whiskerLeft_comp,← middle_assoc,comp_whiskerRight,comp_whiskerRight,
    whiskerLeft_comp]
  monoidal

theorem convolution (x y : F.obj (𝟙_ C) ⟶ 𝟙_ D) (X : C) :
    left F (l F (𝟙_ C) ≫ (x ⊗ₘ y) ≫ (λ_ _).hom) X = left F x X ≫ left F y X := by
  rw [left,left,left,assoc,assoc,← leftUnitor_naturality_assoc (l F X),← whisker_exchange_assoc,
    ll_assoc,comp_whiskerRight,comp_whiskerRight,MonoidalCategory.tensorHom_def,
    comp_whiskerRight]
  monoidal

end SchemeAction
end CatLib