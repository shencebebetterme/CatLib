/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Rigid
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor

/-! # The pivotal structure on the Drinfeld center -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

omit [RigidCategory C] in
private theorem halfBraiding_cross_cap {X T Q : C} [ExactPairing T Q] (b : HalfBraiding X) :
    (b.β Q).inv ▷ T ≫ (α_ X Q T).hom ≫ X ◁ ε_ T Q ≫ (ρ_ X).hom =
      (α_ Q X T).hom ≫ Q ◁ (b.β T).hom ≫ (α_ Q T X).inv ≫ ε_ T Q ▷ X ≫ (λ_ X).hom := by
  apply (cancel_epi ((b.β Q).hom ▷ T)).mp
  have h := b.naturality (ε_ T Q)
  rw [b.monoidal, show (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv from halfBraiding_unit ⟨X, b⟩] at h
  calc
    _ = (α_ X Q T).hom ≫ (X ◁ ε_ T Q ≫ (ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by
      simp [← comp_whiskerRight_assoc]
    _ = _ := by rw [h]; monoidal

omit [RigidCategory C] in
theorem rightMate_with_pairings {U V : C} (p p' : HasRightDual U) (q q' : HasRightDual V) (a : U ⟶ V) :
    @rightAdjointMate C _ _ U V p q a ≫ (rightDualIso p.exact p'.exact).hom =
      (rightDualIso q.exact q'.exact).hom ≫ @rightAdjointMate C _ _ U V p' q' a := by
  change @rightAdjointMate C _ _ U V p q a ≫ @rightAdjointMate C _ _ U U p' p (𝟙 U) =
    @rightAdjointMate C _ _ V V q' q (𝟙 V) ≫ @rightAdjointMate C _ _ U V p' q' a
  rw [← @comp_rightAdjointMate C _ _ U U V p' p q, ← @comp_rightAdjointMate C _ _ U V V p' q' q,
    Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1000000 in
private theorem halfBraiding_mate_tensorPairing {X T : C} (b : HalfBraiding X) :
    @rightAdjointMate C _ _ (X ⊗ T) (T ⊗ X) hasRightDualTensor hasRightDualTensor (b.β T).hom =
      dualCrossing (D := Xᘁ) b (Tᘁ) := by
  let D := (Xᘁ : C)
  let Q := (Tᘁ : C)
  let lhs := @rightAdjointMate C _ _ (X ⊗ T) (T ⊗ X) hasRightDualTensor hasRightDualTensor (b.β T).hom
  have eval : lhs ▷ (X ⊗ T) ≫ ε_ (X ⊗ T) (Q ⊗ D) =
      (D ⊗ Q) ◁ (b.β T).hom ≫ ε_ (T ⊗ X) (D ⊗ Q) :=
    @rightAdjointMate_comp_evaluation C _ _ (X ⊗ T) (T ⊗ X) hasRightDualTensor hasRightDualTensor (b.β T).hom
  let c := dualCrossing (D := D) b Q
  have evc : c ▷ (X ⊗ T) ≫ ε_ (X ⊗ T) (Q ⊗ D) =
      (D ⊗ Q) ◁ (b.β T).hom ≫ ε_ (T ⊗ X) (D ⊗ Q) := by
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ (c ▷ X ≫ (α_ Q D X).hom ≫ Q ◁ ε_ X D ≫ (ρ_ Q).hom) ▷ T ⊗≫ ε_ T Q := by monoidal
      _ = 𝟙 _ ⊗≫ (D ◁ (b.β Q).inv) ▷ T ⊗≫
          (ε_ X D ▷ (Q ⊗ T) ≫ (𝟙_ C) ◁ ε_ T Q) ⊗≫ 𝟙 _ := by
        rw [show c ▷ X ≫ _ = _ from dualCrossing_evaluation b Q]; dsimp [dualCrossingCap]; monoidal
      _ = 𝟙 _ ⊗≫ D ◁ ((b.β Q).inv ▷ T ≫ (α_ X Q T).hom ≫ X ◁ ε_ T Q ≫ (ρ_ X).hom) ⊗≫ ε_ X D := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [halfBraiding_cross_cap]; monoidal
  let eqv := @tensorRightHomEquiv C _ _ (D ⊗ Q) (X ⊗ T) (Q ⊗ D) (𝟙_ C) ExactPairing.tensor
  have hc := congrArg eqv (eval.trans evc.symm)
  apply (cancel_mono (λ_ (Q ⊗ D)).inv).mp
  exact (show eqv (lhs ▷ (X ⊗ T) ≫ ε_ (X ⊗ T) (Q ⊗ D)) = lhs ≫ (λ_ (Q ⊗ D)).inv from
    @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (X ⊗ T) (D ⊗ Q) hasRightDualTensor lhs).symm.trans
    (hc.trans (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (X ⊗ T) (D ⊗ Q) hasRightDualTensor c))

/-- Taking a mate of a half-braiding reverses both tensor orders, giving exactly
the half-braiding on the dual object against the dual of the test strand. -/
theorem halfBraiding_dual_tensor {X T : C} (b : HalfBraiding X) :
    ((b.β T).hom)ᘁ ≫ (rightDualTensorIso X T).hom =
      (rightDualTensorIso T X).hom ≫ ((dualHalfBraiding (D := Xᘁ) b).β (Tᘁ)).hom := by
  change ((b.β T).hom)ᘁ ≫ _ = _ ≫ dualCrossing (D := Xᘁ) b (Tᘁ)
  rw [← halfBraiding_mate_tensorPairing]
  exact rightMate_with_pairings _ hasRightDualTensor _ hasRightDualTensor _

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

attribute [local instance] centerRigid

/-- A pivot commutes with every half-braiding when the center is equipped with its
canonical rigid structure. -/
theorem pivotal_center_comm (p : PivotalStructure C) (Z : Center C) (T : C) :
    p.iso.hom.app Z.1 ▷ T ≫ (((doubleDual (Center C)).obj Z).2.β T).hom =
      (Z.2.β T).hom ≫ T ◁ p.iso.hom.app Z.1 := by
  let F := doubleDual C
  let b := ((doubleDual (Center C)).obj Z).2
  have hcross : (b.β (F.obj T)).hom ≫ (doubleDualTensor T Z.1).hom =
      (doubleDualTensor Z.1 T).hom ≫ F.map (Z.2.β T).hom :=
    (halfBraiding_doubleDual_tensor Z.2).symm
  have hn : F.obj Z.1 ◁ p.iso.hom.app T ≫ (b.β (F.obj T)).hom =
      (b.β T).hom ≫ p.iso.hom.app T ▷ F.obj Z.1 := b.naturality _
  apply (cancel_mono (p.iso.hom.app T ▷ F.obj Z.1)).mp
  change (p.iso.hom.app Z.1 ▷ T ≫ (b.β T).hom) ≫ _ = _
  rw [Category.assoc, ← hn, ← Category.assoc, ← tensorHom_def, Category.assoc, ← tensorHom_def']
  apply (cancel_mono (doubleDualTensor T Z.1).hom).mp
  rw [Category.assoc, hcross, ← Category.assoc, ← p.tensor, Category.assoc, ← p.tensor]
  exact (p.iso.hom.naturality _).symm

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
  iso := NatIso.ofComponents (fun Z => Center.isoMk
    (show Z ⟶ (doubleDual (Center C)).obj Z from ⟨p.iso.hom.app Z.1, pivotal_center_comm p Z⟩))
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
