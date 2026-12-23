/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:56:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Representation
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CenterProduct

/-! # A monoidal section of the forgetful functor from crossings -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Centralizer Bimonad
variable {T : Monad C} [BraidedCategory C]

variable (T) in
def trivialPass (X : C) : Pass T X X where
  app A := (β_ A X).inv ≫ T.η.app A ▷ X
  naturality A B f := by
    change X ◁ f ≫ (β_ B X).inv ≫ _ = (_ ≫ _) ≫ T.map f ▷ X
    erw [braiding_inv_naturality_right_assoc,assoc,← comp_whiskerRight,
      ← comp_whiskerRight,T.unit_naturality]

theorem trivial_natural {X Y : C} (f : X ⟶ Y) (A : C) :
    f ▷ A ≫ (trivialPass T Y).app A = (trivialPass T X).app A ≫ T.obj A ◁ f := by
  dsimp only [trivialPass]
  rw [braiding_inv_naturality_left_assoc,assoc,whisker_exchange]

theorem trivial_empty : trivialPass T (𝟙_ C) = emptyPass T := by
  ext A
  dsimp only [trivialPass,emptyPass]
  rw [← cancel_epi (β_ A (𝟙_ C)).hom,Iso.hom_inv_id_assoc,braiding_tensorUnit_right]
  simp

@[reassoc]
theorem trivial_lift (X A : C) :
    (trivialPass T X).app (T.obj A) ≫ T.μ.app A ▷ X = (β_ (T.obj A) X).inv := by
  dsimp only [trivialPass]
  erw [assoc,← comp_whiskerRight,T.left_unit]
  simp

theorem trivial_stack (X Y : C) :
    stack (trivialPass T X) (trivialPass T Y) = trivialPass T (X ⊗ Y) := by
  ext A
  rw [stack_horizontal,trivial_lift]
  dsimp only [horizontal,trivialPass]
  erw [braiding_tensor_right_inv,whiskerLeft_comp,assoc,associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,braiding_inv_naturality_right,comp_whiskerRight]
  monoidal

variable [IsBimonad T]

theorem trivial_binary (X : C) : Binary (trivialPass T X) (trivialPass T X) := by
  intro A B
  dsimp only [trivialPass,vertical]
  erw [assoc,← comp_whiskerRight,IsBimonad.unit_tensor,braiding_tensor_left_inv,
    MonoidalCategory.tensorHom_def,comp_whiskerRight,comp_whiskerRight,assoc ((β_ A X).inv ▷ B),
    associator_naturality_left_assoc,whiskerLeft_comp,assoc (T.obj A ◁ _),← whisker_exchange_assoc]
  monoidal

theorem trivial_close (X : C) : close (trivialPass T X) = 𝟙 _ := by
  have i : (β_ (𝟙_ C) X).inv = (ρ_ X).hom ≫ (λ_ X).inv := by
    rw [← cancel_epi (β_ (𝟙_ C) X).hom,Iso.hom_inv_id,braiding_tensorUnit_left]
    simp
  dsimp only [close,trivialPass]
  erw [assoc,← comp_whiskerRight_assoc,IsBimonad.unit_one,i]
  simp

end Braided
end CatLib.HopfDouble
