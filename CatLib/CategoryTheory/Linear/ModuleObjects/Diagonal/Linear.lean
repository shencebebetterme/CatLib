/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:51:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Monoidal


/-! # Linearity of the diagonal tensor product
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {H : Type*} [Ring H] [Bialgebra k H]
open Coalgebra

variable {X Y Z : ModuleObjects k H C}

@[simp] theorem hom_tensor {W : ModuleObjects k H C} (f : X ⟶ Y) (g : Z ⟶ W) :
    hom (f ⊗ₘ g) = hom f ⊗ₘ hom g := rfl

@[simp] theorem hom_left (X : ModuleObjects k H C) (g : Y ⟶ Z) :
    hom (X ◁ g) = X.obj ◁ hom g := id_tensorHom _ _

@[simp] theorem hom_right (f : X ⟶ Y) (Z : ModuleObjects k H C) :
    hom (f ▷ Z) = hom f ▷ Z.obj := tensorHom_id _ _

scoped instance preadditive : MonoidalPreadditive (ModuleObjects k H C) where
  whiskerLeft_zero := by
    intro X Y Z
    apply ext
    rw [hom_left, hom_zero, hom_zero, MonoidalPreadditive.whiskerLeft_zero]
  zero_whiskerRight := by
    intro X Y Z
    apply ext
    rw [hom_right, hom_zero, hom_zero, MonoidalPreadditive.zero_whiskerRight]
  whiskerLeft_add := by
    intro X Y Z f g
    apply ext
    rw [hom_left, hom_add, hom_add, hom_left, hom_left, MonoidalPreadditive.whiskerLeft_add]
  add_whiskerRight := by
    intro X Y Z f g
    apply ext
    rw [hom_right, hom_add, hom_add, hom_right, hom_right, MonoidalPreadditive.add_whiskerRight]

scoped instance linear : MonoidalLinear k (ModuleObjects k H C) where
  whiskerLeft_smul := by
    intro X Y Z a f
    apply ext
    rw [hom_left, hom_smul, hom_smul, hom_left, MonoidalLinear.whiskerLeft_smul]
  smul_whiskerRight := by
    intro a Y Z f X
    apply ext
    rw [hom_right, hom_smul, hom_smul, hom_right, MonoidalLinear.smul_whiskerRight]

def forgetLeft (X : ModuleObjects k H C) :
    tensorLeft X ⋙ forget k H C ≅ forget k H C ⋙ tensorLeft X.obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro Y Z g
    change hom (X ◁ g) ≫ 𝟙 _ = 𝟙 _ ≫ X.obj ◁ hom g
    rw [comp_id, id_comp, hom_left])

def forgetRight (X : ModuleObjects k H C) :
    tensorRight X ⋙ forget k H C ≅ forget k H C ⋙ tensorRight X.obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro Y Z g
    change hom (g ▷ X) ≫ 𝟙 _ = 𝟙 _ ≫ hom g ▷ X.obj
    rw [comp_id, id_comp, hom_right])

end CatLib.ModuleObjects.Diagonal
