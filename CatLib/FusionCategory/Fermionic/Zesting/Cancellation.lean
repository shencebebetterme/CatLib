/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:10:41 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Raw

/-! # Cancelling two copies of the gluing object -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
open Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {f : C} (e : f ⊗ f ≅ 𝟙_ C)

def contract (X : C) : f ⊗ (f ⊗ X) ≅ X :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _

omit [BraidedCategory C] in
@[reassoc] theorem contract_natural {X Y : C} (g : X ⟶ Y) :
    f ◁ f ◁ g ≫ (contract e Y).hom = (contract e X).hom ≫ g := by
  simp only [contract,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
  simp only [← id_tensorHom,associator_inv_naturality_assoc,← tensorHom_id,
    tensorHom_comp_tensorHom_assoc,id_tensorHom_id,Category.comp_id,Category.id_comp]
  rw [show e.hom ⊗ₘ g = (e.hom ▷ X) ≫ (𝟙_ C) ◁ g from tensorHom_def _ _,
    Category.assoc,leftUnitor_naturality,Category.assoc,Category.assoc,tensorHom_id]

omit [BraidedCategory C] in
theorem contract_right (X Y : C) :
    (contract e X).hom ▷ Y = (α_ f (f ⊗ X) Y).hom ≫
      f ◁ (α_ f X Y).hom ≫ (contract e (X ⊗ Y)).hom := by
  simp only [contract,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
  monoidal

def move (f X Y : C) : f ⊗ (X ⊗ Y) ≅ X ⊗ (f ⊗ Y) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ f X) _ ≪≫ α_ _ _ _

theorem two_moves (f X Y : C) :
    f ◁ (move f X Y).hom ≫ (move f X (f ⊗ Y)).hom =
      (α_ f f (X ⊗ Y)).inv ≫ (move (f ⊗ f) X Y).hom ≫ X ◁ (α_ f f Y).hom := by
  simp only [move,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,braiding_tensor_left_hom]
  monoidal

theorem contract_left (X Y : C) :
    (contract e (X ⊗ Y)).hom =
      f ◁ (move f X Y).hom ≫ (move f X (f ⊗ Y)).hom ≫ X ◁ (contract e Y).hom := by
  rw [← Category.assoc,two_moves]
  have m : (move (f ⊗ f) X Y).hom ≫ X ◁ (e.hom ▷ Y) ≫ X ◁ (λ_ Y).hom =
      e.hom ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by
    rw [show (move (f ⊗ f) X Y).hom ≫ X ◁ (e.hom ▷ Y) ≫ X ◁ (λ_ Y).hom =
      (α_ _ _ _).inv ≫ ((β_ (f ⊗ f) X).hom ≫ X ◁ e.hom) ▷ Y ≫
        (α_ _ _ _).hom ≫ X ◁ (λ_ Y).hom by
          simp only [move,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]; monoidal]
    rw [← braiding_naturality_left,braiding_tensorUnit_left]
    monoidal
  simp only [contract,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeft_comp,
    Category.assoc]
  rw [← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,Category.id_comp,m]

end CatLib.Fermionic.Zest