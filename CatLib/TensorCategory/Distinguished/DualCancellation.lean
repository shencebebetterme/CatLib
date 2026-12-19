/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:35:02 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordPower
public import CatLib.CategoryTheory.Monoidal.Bimonad.TensorMates
public import CatLib.FusionCategory.Center.Pivotal

/-! # Cancelling left and right double duals with their tensor comparisons -/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Category FusionCenter
set_option maxHeartbeats 600000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option backward.isDefEq.respectTransparency false

section
variable [RightRigidCategory C]

/-- Cancel a left dual followed by a right dual. -/
def cancelDual (X : C) [HasLeftDual X] : X ≅ ((ᘁX : C)ᘁ : C) :=
  rightDualIso (HasLeftDual.exact (Y := X)) (RightRigidCategory.rightDual _).exact

theorem cancelDual_nat {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    f ≫ (cancelDual Y).hom = (cancelDual X).hom ≫ (ᘁf)ᘁ := by
  let x := @HasRightDual.mk C _ _ (ᘁX : C) X (HasLeftDual.exact (Y := X))
  let y := @HasRightDual.mk C _ _ (ᘁY : C) Y (HasLeftDual.exact (Y := Y))
  have h := rightMate_with_pairings y (RightRigidCategory.rightDual _)
    x (RightRigidCategory.rightDual _) (ᘁf)
  have g : @rightAdjointMate C _ _ (ᘁY) (ᘁX) y x (ᘁf) = f := Bimonad.right_of_left f
  rw [g] at h
  exact h

theorem cancelDual_tensor (X Y : C) [HasLeftDual X] [HasLeftDual Y] [HasLeftDual (X ⊗ Y)] :
    (cancelDual (X ⊗ Y)).hom ≫ (leftDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (ᘁY : C) (ᘁX : C)).hom = (cancelDual X).hom ⊗ₘ (cancelDual Y).hom := by
  have h := @cancelDual_nat C _ _ _ (X ⊗ Y) (X ⊗ Y) _ hasLeftDualTensor (𝟙 _)
  rw [id_comp] at h
  erw [← assoc,← show (@cancelDual C _ _ _ (X ⊗ Y) hasLeftDualTensor).hom =
      (cancelDual (X ⊗ Y)).hom ≫ (leftDualTensorIso X Y).invᘁ from h]
  let x := @HasRightDual.mk C _ _ (ᘁX : C) X (HasLeftDual.exact (Y := X))
  let y := @HasRightDual.mk C _ _ (ᘁY : C) Y (HasLeftDual.exact (Y := Y))
  let S := (ᘁY : C) ⊗ (ᘁX : C)
  let p : HasRightDual S := @hasRightDualTensor C _ _ _ _ y x
  let q : HasRightDual S := @hasRightDualTensor C _ _ _ _ (RightRigidCategory.rightDual (ᘁY : C)) (RightRigidCategory.rightDual (ᘁX : C))
  let r := RightRigidCategory.rightDual S
  change @rightAdjointMate C _ _ S S r p (𝟙 _) ≫ @rightAdjointMate C _ _ S S q r (𝟙 _) = _
  rw [← @comp_rightAdjointMate C _ _ S S S q r p,comp_id]
  have e := @tensorPairing_rightMate C _ _ (ᘁY) (ᘁY) (ᘁX) (ᘁX)
    (RightRigidCategory.rightDual _) y (RightRigidCategory.rightDual _) x (𝟙 _) (𝟙 _)
  rw [id_tensorHom_id] at e
  exact e

end


variable [RigidCategory C]

theorem cancelDual_inv_nat {X Y : C} (f : X ⟶ Y) :
    (ᘁf)ᘁ ≫ (cancelDual Y).inv = (cancelDual X).inv ≫ f := by
  apply (cancel_epi (cancelDual X).hom).mp
  rw [← assoc,← cancelDual_nat,assoc,Iso.hom_inv_id,comp_id,Iso.hom_inv_id_assoc]

theorem cancelDual_inv_tensor (X Y : C) :
    (cancelDual (X ⊗ Y)).inv = (leftDualTensorIso X Y).invᘁ ≫
      (rightDualTensorIso (ᘁY : C) (ᘁX : C)).hom ≫ ((cancelDual X).inv ⊗ₘ (cancelDual Y).inv) := by
  apply (cancel_epi (cancelDual (X ⊗ Y)).hom).mp
  rw [Iso.hom_inv_id,reassoc_of% cancelDual_tensor X Y,tensorHom_comp_tensorHom]
  simp

/-- The double left dual followed by the double right dual cancels naturally. -/
def cancelDouble (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] :
    𝟭 C ≅ doubleLeftDual C ⋙ doubleDual C :=
  NatIso.ofComponents (fun X => cancelDual X ≪≫ dualIso (cancelDual (ᘁX : C)).symm) fun {X Y} f => by
    change f ≫ (cancelDual Y).hom ≫ (cancelDual (ᘁY : C)).invᘁ =
      ((cancelDual X).hom ≫ (cancelDual (ᘁX : C)).invᘁ) ≫ ((ᘁ(ᘁf))ᘁ)ᘁ
    rw [← assoc,cancelDual_nat,assoc,assoc,← comp_rightAdjointMate,← comp_rightAdjointMate,
      cancelDual_inv_nat]


/-- Cancelling the two double duals is compatible with their tensorators. -/
theorem cancelDouble_tensor (X Y : C) :
    (cancelDouble C).hom.app (X ⊗ Y) =
      ((cancelDouble C).hom.app X ⊗ₘ (cancelDouble C).hom.app Y) ≫
        (composite (leftTensorator C) (rightTensorator C) X Y).hom := by
  let A := (ᘁX : C)
  let B := (ᘁY : C)
  let U := (ᘁA : C)
  let V := (ᘁB : C)
  let l := leftDualTensorIso X Y
  let r := rightDualTensorIso B A
  let x := (cancelDual A).inv
  let y := (cancelDual B).inv
  let t := rightDualTensorIso (Vᘁ : C) (Uᘁ : C)
  have nat : (y ⊗ₘ x)ᘁ = r.hom ≫ (xᘁ ⊗ₘ yᘁ) ≫ t.inv := by
    apply (cancel_mono t.hom).mp
    rw [assoc,assoc,Iso.inv_hom_id,comp_id]
    exact rightDualTensor_natural y x
  have e : (cancelDual (ᘁ(X ⊗ Y) : C)).inv =
      ((doubleLeftDualTensor X Y).hom)ᘁ ≫
        (rightDualTensorIso U V).hom ≫ (y ⊗ₘ x) ≫ l.inv := by
    have h := cancelDual_inv_nat l.hom
    apply (cancel_mono l.hom).mp
    rw [← h,cancelDual_inv_tensor]
    change _ = ((((leftDualTensorIso B A).inv ≫ ᘁl.hom)ᘁ) ≫ _) ≫ _
    rw [comp_rightAdjointMate]
    simp only [assoc,Iso.inv_hom_id,comp_id]
    rfl
  change (cancelDual (X ⊗ Y)).hom ≫ (cancelDual (ᘁ(X ⊗ Y) : C)).invᘁ =
    (((cancelDual X).hom ≫ xᘁ) ⊗ₘ ((cancelDual Y).hom ≫ yᘁ)) ≫
      (t.inv ≫ (rightDualTensorIso U V).homᘁ) ≫ (((doubleLeftDualTensor X Y).hom)ᘁ)ᘁ
  rw [e,comp_rightAdjointMate,comp_rightAdjointMate,comp_rightAdjointMate,nat]
  simp only [assoc]
  rw [reassoc_of% cancelDual_tensor X Y,← assoc,tensorHom_comp_tensorHom]

end CatLib.Radford
