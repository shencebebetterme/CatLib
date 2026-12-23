/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:05:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreSource

/-! # Tensor and unit formulas for transposition and evaluation -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory Category FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
attribute [local instance 2000] RightRigidCategory.rightDual

variable {X Y U V T : C}

theorem curry_unit (f : T ⟶ U) :
    tensorRightHomEquiv T (𝟙_ C) _ U ((ρ_ T).hom ≫ f) ≫ U ◁ unitRightDual.hom =
      f ≫ (ρ_ U).inv := by
  dsimp [tensorRightHomEquiv]
  rw [assoc,assoc,assoc,← whisker_exchange,← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc,show η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ unitRightDual.hom =
      (ρ_ (𝟙_ C)).inv from rightDualIso_coevaluation (RightRigidCategory.rightDual _).exact
        exactPairingUnit]
  monoidal

theorem curry_tensor (f : (T ⊗ X) ⊗ Y ⟶ U) :
    tensorRightHomEquiv T (X ⊗ Y) _ U ((α_ T X Y).inv ≫ f) ≫ U ◁ (rightDualTensorIso X Y).hom =
      tensorRightHomEquiv T X (Xᘁ) (U ⊗ Yᘁ) (tensorRightHomEquiv (T ⊗ X) Y (Yᘁ) U f) ≫
        (α_ U (Yᘁ) (Xᘁ)).hom := by
  dsimp [tensorRightHomEquiv]
  rw [assoc,assoc,assoc,← whisker_exchange,← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc,show η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom =
      η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) from rightDualIso_coevaluation (RightRigidCategory.rightDual _).exact
        ExactPairing.tensor,ExactPairing.tensor_coevaluation]
  monoidal

theorem curry_action (f : T ⊗ X ⟶ U) :
    tensorRightHomEquiv (V ⊗ T) X (Xᘁ) (V ⊗ U) ((α_ V T X).hom ≫ V ◁ f) =
      V ◁ tensorRightHomEquiv T X (Xᘁ) U f ≫ (α_ V U (Xᘁ)).inv := by
  dsimp [tensorRightHomEquiv]
  monoidal

theorem unit_cap :
    (doubleDualUnit (C := C)).hom ▷ ((𝟙_ C)ᘁ) ≫ ε_ ((𝟙_ C)ᘁ) (((𝟙_ C)ᘁ)ᘁ) =
      (𝟙_ C) ◁ unitRightDual.hom ≫ (λ_ _).hom := by
  change ((unitRightDual (C := C)).inv ≫ (unitRightDual (C := C)).homᘁ) ▷ _ ≫ _ = _
  rw [comp_whiskerRight,assoc,rightAdjointMate_comp_evaluation,← whisker_exchange_assoc]
  have e := rightDualIso_evaluation (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  change (unitRightDual (C := C)).hom ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = ε_ (𝟙_ C) (𝟙_ C)ᘁ at e
  rw [← e,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,id_comp]
  monoidal

theorem tensor_cap (X Y : C) :
    (doubleDualTensor X Y).hom ▷ ((X ⊗ Y)ᘁ) ≫ ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ) =
      (((Xᘁ)ᘁ : C) ⊗ ((Yᘁ)ᘁ : C)) ◁ (rightDualTensorIso X Y).hom ≫
        ε_ ((Yᘁ : C) ⊗ Xᘁ) (((Xᘁ)ᘁ : C) ⊗ (Yᘁ)ᘁ) := by
  change ((rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv ≫ (rightDualTensorIso X Y).homᘁ) ▷ _ ≫ _ = _
  rw [comp_whiskerRight,assoc,rightAdjointMate_comp_evaluation,← whisker_exchange_assoc]
  have e := rightDualIso_evaluation (RightRigidCategory.rightDual ((Yᘁ : C) ⊗ Xᘁ)).exact
    (ExactPairing.tensor (X₁ := (Yᘁ : C)) (X₂ := (Xᘁ : C)) (Y₁ := ((Yᘁ)ᘁ : C)) (Y₂ := ((Xᘁ)ᘁ : C)))
  change (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom ▷ _ ≫ ε_ _ _ = ε_ _ _ at e
  rw [← e,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,id_comp]

end CatLib.ActionEnd.Serre
