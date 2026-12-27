/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Rigid
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
import CatLib.TensorCategory.Center.Pivotal

/-! # The pivotal structure on the Drinfeld center -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

omit [RigidCategory C] in
theorem rightMate_with_pairings {U V : C} (p p' : HasRightDual U) (q q' : HasRightDual V) (a : U ⟶ V) :
    @rightAdjointMate C _ _ U V p q a ≫ (rightDualIso p.exact p'.exact).hom =
      (rightDualIso q.exact q'.exact).hom ≫ @rightAdjointMate C _ _ U V p' q' a := by
  change @rightAdjointMate C _ _ U V p q a ≫ @rightAdjointMate C _ _ U U p' p (𝟙 U) =
    @rightAdjointMate C _ _ V V q' q (𝟙 V) ≫ @rightAdjointMate C _ _ U V p' q' a
  rw [← @comp_rightAdjointMate C _ _ U U V p' p q, ← @comp_rightAdjointMate C _ _ U V V p' q' q,
    Category.id_comp, Category.comp_id]

attribute [local instance] centerRigid

/-- Taking a mate of a half-braiding reverses both tensor orders, giving exactly
the half-braiding on the dual object against the dual of the test strand. -/
theorem halfBraiding_dual_tensor {X T : C} (b : HalfBraiding X) :
    ((b.β T).hom)ᘁ ≫ (rightDualTensorIso X T).hom =
      (rightDualTensorIso T X).hom ≫ ((dualHalfBraiding (D := Xᘁ) b).β (Tᘁ)).hom := by
  rw [rightAdjointMate_comp_rightDualTensorIso_hom, b.rightMate_tensor]
  exact congrArg ((rightDualTensorIso T X).hom ≫ ·)
    (Center.dual_crossing_eq_rotate (C := C) ⟨X, b⟩ (Tᘁ : C)).symm

/-- Two dualizations transport the central crossing through the tensor comparison of
double duals. -/
theorem halfBraiding_doubleDual_tensor {X T : C} (b : HalfBraiding X) :
    (doubleDualTensor X T).hom ≫ (doubleDual C).map (b.β T).hom =
      ((dualHalfBraiding (D := (Xᘁ)ᘁ) (dualHalfBraiding (D := Xᘁ) b)).β ((Tᘁ)ᘁ)).hom ≫
        (doubleDualTensor T X).hom := by
  let d := dualHalfBraiding (D := Xᘁ) b
  let dd := dualHalfBraiding (D := (Xᘁ)ᘁ) d
  have h := halfBraiding_dual_tensor (T := Tᘁ) d
  have hi : (rightDualTensorIso (Tᘁ) (Xᘁ)).inv ≫ ((d.β (Tᘁ)).hom)ᘁ =
      (dd.β ((Tᘁ)ᘁ)).hom ≫ (rightDualTensorIso (Xᘁ) (Tᘁ)).inv := by
    apply (cancel_mono (rightDualTensorIso (Xᘁ) (Tᘁ)).hom).mp
    simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hr := congrArg rightAdjointMate (halfBraiding_dual_tensor (T := T) b)
  simp only [comp_rightAdjointMate] at hr
  change ((rightDualTensorIso (Tᘁ) (Xᘁ)).inv ≫ (rightDualTensorIso X T).homᘁ) ≫ _ =
    (dd.β ((Tᘁ)ᘁ)).hom ≫ (rightDualTensorIso (Xᘁ) (Tᘁ)).inv ≫ (rightDualTensorIso T X).homᘁ
  rw [Category.assoc, show (rightDualTensorIso X T).homᘁ ≫ (doubleDual C).map (b.β T).hom = _ from hr,
    ← Category.assoc, hi, Category.assoc]

/-- A pivot commutes with every half-braiding when the center is equipped with its
canonical rigid structure. -/
theorem pivotal_center_comm (p : PivotalStructure C) (Z : Center C) (T : C) :
    p.iso.hom.app Z.1 ▷ T ≫ (((doubleDual (Center C)).obj Z).2.β T).hom =
      (Z.2.β T).hom ≫ T ◁ p.iso.hom.app Z.1 := by
  let := p
  exact Z.2.pivotalIso_hom_comm (Zᘁ : Center C).2 (((Zᘁ : Center C)ᘁ : Center C).2)
    (Center.dual_crossing_eq_rotate Z) (Center.dual_crossing_eq_rotate (Zᘁ : Center C)) T

/-- The inverse pivot also intertwines the central crossings. -/
theorem pivotal_center_inv_comm (p : PivotalStructure C) (Z : Center C) (T : C) :
    p.iso.inv.app Z.1 ▷ T ≫ (Z.2.β T).hom =
      (((doubleDual (Center C)).obj Z).2.β T).hom ≫ T ◁ p.iso.inv.app Z.1 :=
  Iso.inv_whiskerRight_comm_of_hom (p.iso.app Z.1) (pivotal_center_comm p Z T)

@[simp] theorem centerRightMate_underlying {Z W : Center C} (f : Z ⟶ W) : (fᘁ).f = (f.f)ᘁ := by
  simp only [rightAdjointMate, Center.comp_f, Center.rightUnitor_inv_f, Center.whiskerLeft_f,
    Center.whiskerRight_f, Center.associator_inv_f, Center.leftUnitor_hom_f]
  rfl

@[simp] theorem centerDoubleDual_map {Z W : Center C} (f : Z ⟶ W) :
    ((doubleDual (Center C)).map f).f = (doubleDual C).map f.f := by
  change (((fᘁ)ᘁ).f) = _
  rw [centerRightMate_underlying, centerRightMate_underlying]; rfl

@[simp] theorem centerTensorDual_hom (Z W : Center C) :
    (rightDualTensorIso Z W).hom.f = (rightDualTensorIso Z.1 W.1).hom := by
  simp only [rightDualTensorIso, rightDualIso, rightAdjointMate, Center.comp_f, Center.id_f,
    Center.rightUnitor_inv_f, Center.whiskerLeft_f, Center.whiskerRight_f, Center.associator_inv_f,
    Center.leftUnitor_hom_f]
  simp [ExactPairing.tensor_coevaluation, monoidalComp]
  rfl

@[simp] theorem centerTensorDual_inv (Z W : Center C) :
    (rightDualTensorIso Z W).inv.f = (rightDualTensorIso Z.1 W.1).inv := by
  have : IsIso (rightDualTensorIso Z W).hom.f :=
    (Center.forget C).map_isIso (rightDualTensorIso Z W).hom
  apply (cancel_epi (rightDualTensorIso Z W).hom.f).mp
  rw [← Center.comp_f, Iso.hom_inv_id, Center.id_f, centerTensorDual_hom, Iso.hom_inv_id]

@[simp] theorem centerDoubleDualTensor_hom (Z W : Center C) :
    (doubleDualTensor Z W).hom.f = (doubleDualTensor Z.1 W.1).hom := by
  simp only [doubleDualTensor, Iso.trans_hom, Iso.symm_hom, dualIso, Center.comp_f,
    centerRightMate_underlying, centerTensorDual_inv, centerTensorDual_hom]
  rfl

/-- The ambient pivotal isomorphism lifts to a pivotal structure of the center. -/
def centerPivotal (p : PivotalStructure C) : PivotalStructure (Center C) where
  iso := NatIso.ofComponents (fun Z =>
    { hom := ⟨p.iso.hom.app Z.1, pivotal_center_comm p Z⟩
      inv := ⟨p.iso.inv.app Z.1, pivotal_center_inv_comm p Z⟩
      hom_inv_id := by apply Center.ext; exact (p.iso.app Z.1).hom_inv_id
      inv_hom_id := by apply Center.ext; exact (p.iso.app Z.1).inv_hom_id })
    (fun f => by
      apply Center.ext
      simp only [Center.comp_f, centerDoubleDual_map]
      exact p.iso.hom.naturality f.f)
  tensor Z W := by
    apply Center.ext
    simp only [Center.comp_f, Center.tensor_f, centerDoubleDualTensor_hom]
    exact p.tensor Z.1 W.1

/-- Sphericity ascends along the canonical pivotal lift to the center. -/
theorem centerPivotal_spherical {p : PivotalStructure C} (h : p.IsSpherical) :
    (centerPivotal p).IsSpherical := by
  intro Z
  apply End.ext
  apply Center.ext
  exact congrArg End.asHom (h Z.1)

end CatLib.FusionCenter
