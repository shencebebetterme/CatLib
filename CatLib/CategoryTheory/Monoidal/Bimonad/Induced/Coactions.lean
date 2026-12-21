/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:02:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.LaxCenter
public import CatLib.CategoryTheory.Monoidal.Bimonad.HopfAdjunction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Canonical bicoactions of the image of the tensor unit -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)

def l (X : C) : F.obj X ⟶ H ⊗ F.obj X := F.map (λ_ X).inv ≫ δ F _ _
def r (X : C) : F.obj X ⟶ F.obj X ⊗ H := F.map (ρ_ X).inv ≫ δ F _ _

@[instance_reducible] def coalgebra : ComonObj H := by
  let := ComonObj.instTensorUnit C
  let q : ComonObj H := Functor.obj.instComonObj (𝟙_ C) F
  have ep : q.counit = η F := by
    change F.map (𝟙 (𝟙_ C)) ≫ η F = η F
    rw [F.map_id,id_comp]
  exact {
    counit := η F
    comul := l F (𝟙_ C)
    counit_comul := by rw [← ep]; exact q.counit_comul
    comul_counit := by rw [← ep]; exact q.comul_counit
    comul_assoc := q.comul_assoc }

theorem at_unit : r F (𝟙_ C) = l F (𝟙_ C) := by
  rw [r,l,show (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv by monoidal]

@[reassoc] theorem l_nat {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ l F Y = l F X ≫ H ◁ F.map f := by
  rw [l,l,assoc,δ_natural_right,← F.map_comp_assoc,← F.map_comp_assoc,leftUnitor_inv_naturality]

@[reassoc] theorem r_nat {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ r F Y = r F X ≫ F.map f ▷ H := by
  rw [r,r,assoc,δ_natural_left,← F.map_comp_assoc,← F.map_comp_assoc,rightUnitor_inv_naturality]

@[reassoc] theorem l_tensor (X Y : C) :
    l F (X ⊗ Y) ≫ H ◁ δ F X Y =
      δ F X Y ≫ l F X ▷ F.obj Y ≫ (α_ _ _ _).hom := by
  rw [l,l,leftUnitor_tensor_inv,F.map_comp,assoc,assoc,← associativity,
    comp_whiskerRight,assoc,δ_natural_left_assoc]

@[reassoc] theorem r_tensor (X Y : C) :
    r F (X ⊗ Y) ≫ δ F X Y ▷ H =
      δ F X Y ≫ F.obj X ◁ r F Y ≫ (α_ _ _ _).inv := by
  rw [r,r,rightUnitor_tensor_inv,F.map_comp,assoc,assoc,← associativity_inv,
    whiskerLeft_comp,assoc,δ_natural_right_assoc]

@[reassoc] theorem middle (X Y : C) :
    δ F X Y ≫ r F X ▷ F.obj Y ≫ (α_ _ _ _).hom =
      δ F X Y ≫ F.obj X ◁ l F Y := by
  rw [r,l,comp_whiskerRight,assoc,δ_natural_left_assoc,associativity,← F.map_comp_assoc,
    triangle_assoc_comp_right_inv,whiskerLeft_comp,δ_natural_right_assoc]

@[reassoc] theorem ll (X : C) :
    l F X ≫ H ◁ l F X = l F X ≫ l F (𝟙_ C) ▷ F.obj X ≫ (α_ _ _ _).hom := by
  rw [← at_unit]
  conv_lhs => lhs; unfold l
  conv_rhs => lhs; unfold l
  rw [assoc,assoc,← middle]

@[reassoc] theorem rr (X : C) :
    r F X ≫ r F X ▷ H ≫ (α_ _ _ _).hom = r F X ≫ F.obj X ◁ l F (𝟙_ C) := by
  conv_lhs => lhs; unfold r
  conv_rhs => lhs; unfold r
  rw [assoc,assoc,middle]

@[reassoc] theorem lr (X : C) :
    l F X ≫ H ◁ r F X = r F X ≫ l F X ▷ H ≫ (α_ _ _ _).hom := by
  rw [r,whiskerLeft_comp,← l_nat_assoc,l_tensor,assoc]

end CatLib.Bimonad.Induced
