/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:12:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.ScalarMonodromy

/-! # Fermionic zesting on homogeneous objects

Keep the gluing object at the left edge of each odd-odd product.
The scalar on three odd inputs is measured relative to the positive
crossing of the gluing object past the first input.
-/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable (f : C)

def tensor (a b : Bool) (X Y : C) : C :=
  match a,b with
  | true,true => f ⊗ (X ⊗ Y)
  | false,_ => X ⊗ Y
  | true,false => X ⊗ Y

def pair (a b : Bool) {X Y U V : C} (g : X ⟶ U) (h : Y ⟶ V) :
    tensor f a b X Y ⟶ tensor f a b U V :=
  match a,b with
  | true,true => f ◁ (g ⊗ₘ h)
  | false,_ => g ⊗ₘ h
  | true,false => g ⊗ₘ h

def scale {X Y : C} (z : ℂˣ) (e : X ≅ Y) : X ≅ Y where
  hom := (z : ℂ) • e.hom
  inv := (↑z⁻¹ : ℂ) • e.inv
  hom_inv_id := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul]
  inv_hom_id := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul]

/-- Reassociate with a single copy of f at the far left. -/
def reassociate (X Y Z : C) : (f ⊗ (X ⊗ Y)) ⊗ Z ≅ f ⊗ (X ⊗ (Y ⊗ Z)) :=
  α_ _ _ _ ≪≫ whiskerLeftIso f (α_ X Y Z)

/-- Move the copy of f into the right subtree. -/
def slide (X Y Z : C) : f ⊗ (X ⊗ (Y ⊗ Z)) ≅ X ⊗ (f ⊗ (Y ⊗ Z)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ f X) _ ≪≫ α_ _ _ _

def assoc (w : ℂˣ) (a b c : Bool) (X Y Z : C) :
    tensor f (a ^^ b) c (tensor f a b X Y) Z ≅
    tensor f a (b ^^ c) X (tensor f b c Y Z) :=
  match a,b,c with
  | false,false,_ => α_ _ _ _
  | false,true,false => α_ _ _ _
  | true,false,false => α_ _ _ _
  | true,true,false => reassociate f X Y Z
  | true,false,true => whiskerLeftIso f (α_ X Y Z)
  | false,true,true => whiskerLeftIso f (α_ X Y Z) ≪≫ slide f X Y Z
  | true,true,true => scale w (reassociate f X Y Z ≪≫ slide f X Y Z)

def crossing (v : ℂˣ) (a b : Bool) (X Y : C) :
    tensor f a b X Y ≅ tensor f b a Y X :=
  match a,b with
  | true,true => scale v (whiskerLeftIso f (β_ X Y))
  | false,false => β_ X Y
  | false,true => β_ X Y
  | true,false => β_ X Y

end CatLib.Fermionic.Zest