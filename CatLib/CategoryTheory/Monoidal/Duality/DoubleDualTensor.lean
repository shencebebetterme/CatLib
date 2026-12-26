/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

public import CatLib.TensorCategory.Pivotal.Structure

/-! # Naturality of the tensor comparison of the double dual -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter

variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem mate_eq_of_evaluation {A B : C} [HasRightDual A] [HasRightDual B]
    (f : A ⟶ B) (q : Bᘁ ⟶ Aᘁ)
    (h : q ▷ A ≫ ε_ A (Aᘁ) = Bᘁ ◁ f ≫ ε_ B (Bᘁ)) : fᘁ = q := by
  apply (cancel_mono (λ_ _).inv).mp
  simpa using congrArg (tensorRightHomEquiv (Bᘁ) A (Aᘁ) (𝟙_ C)) h.symm

set_option maxHeartbeats 1000000 in
private theorem evaluation_tensor_whiskerRight {A A' : C} (B : C)
    [HasRightDual A] [HasRightDual A'] [HasRightDual B] (f : A ⟶ A') :
    (Bᘁ ◁ fᘁ) ▷ (A ⊗ B) ≫ ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) =
      (Bᘁ ⊗ A'ᘁ) ◁ (f ▷ B) ≫ ε_ (A' ⊗ B) (Bᘁ ⊗ A'ᘁ) := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ ((fᘁ ▷ A ≫ ε_ A (Aᘁ)) ▷ B) ⊗≫ ε_ B (Bᘁ) := by monoidal
    _ = _ := by rw [rightAdjointMate_comp_evaluation]; monoidal

set_option maxHeartbeats 1000000 in
private theorem evaluation_tensor_whiskerLeft (A : C) {B B' : C}
    [HasRightDual A] [HasRightDual B] [HasRightDual B'] (g : B ⟶ B') :
    (gᘁ ▷ Aᘁ) ▷ (A ⊗ B) ≫ ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) =
      (B'ᘁ ⊗ Aᘁ) ◁ (A ◁ g) ≫ ε_ (A ⊗ B') (B'ᘁ ⊗ Aᘁ) := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (gᘁ ▷ ((Aᘁ ⊗ A) ⊗ B) ≫ Bᘁ ◁ (ε_ A (Aᘁ) ▷ B)) ⊗≫ ε_ B (Bᘁ) := by monoidal
    _ = 𝟙 _ ⊗≫ (B'ᘁ : C) ◁ (ε_ A (Aᘁ) ▷ B) ⊗≫ (gᘁ ▷ B ≫ ε_ B (Bᘁ)) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (B'ᘁ : C) ◁ (ε_ A (Aᘁ) ▷ B ≫ (𝟙_ C) ◁ g) ⊗≫ ε_ B' (B'ᘁ) := by
      rw [rightAdjointMate_comp_evaluation]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- For the tensor pairing, the mate of a tensor is the tensor of the mates in reverse order. -/
theorem tensorPairing_rightMate {A A' B B' : C}
    [HasRightDual A] [HasRightDual A'] [HasRightDual B] [HasRightDual B']
    (f : A ⟶ A') (g : B ⟶ B') :
    @rightAdjointMate C _ _ (A ⊗ B) (A' ⊗ B') hasRightDualTensor hasRightDualTensor
      (f ⊗ₘ g) = gᘁ ⊗ₘ fᘁ := by
  let : HasRightDual (A ⊗ B) := hasRightDualTensor
  let : HasRightDual (A' ⊗ B) := hasRightDualTensor
  let : HasRightDual (A' ⊗ B') := hasRightDualTensor
  have hf := @mate_eq_of_evaluation C _ _ (A ⊗ B) (A' ⊗ B) hasRightDualTensor
    hasRightDualTensor (f ▷ B) (Bᘁ ◁ fᘁ) (evaluation_tensor_whiskerRight B f)
  have hg := @mate_eq_of_evaluation C _ _ (A' ⊗ B) (A' ⊗ B') hasRightDualTensor
    hasRightDualTensor (A' ◁ g) (gᘁ ▷ A'ᘁ) (evaluation_tensor_whiskerLeft A' g)
  rw [tensorHom_def f g, @comp_rightAdjointMate _ _ _ _ _ _ _ (hasRightDualTensor (X := A') (Y := B)) _,
    hf, hg, tensorHom_def]
  rfl

private theorem rightDualIso_natural {U V : C} (u₁ u₂ : HasRightDual U)
    (v₁ v₂ : HasRightDual V) (f : U ⟶ V) :
    @rightAdjointMate C _ _ U V u₁ v₁ f ≫ (rightDualIso u₁.exact u₂.exact).hom =
      (rightDualIso v₁.exact v₂.exact).hom ≫ @rightAdjointMate C _ _ U V u₂ v₂ f := by
  change @rightAdjointMate C _ _ U V u₁ v₁ f ≫
      @rightAdjointMate C _ _ U U u₂ u₁ (𝟙 U) =
    @rightAdjointMate C _ _ V V v₂ v₁ (𝟙 V) ≫ @rightAdjointMate C _ _ U V u₂ v₂ f
  rw [← @comp_rightAdjointMate C _ _ U U V u₂ u₁ v₁,
    ← @comp_rightAdjointMate C _ _ U V V u₂ v₂ v₁, Category.id_comp, Category.comp_id]

variable [RightRigidCategory C]

/-- The canonical reversal of a tensor product under right duality is natural in both factors. -/
theorem rightDualTensor_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g)ᘁ ≫ (rightDualTensorIso A B).hom =
      (rightDualTensorIso A' B').hom ≫ (gᘁ ⊗ₘ fᘁ) := by
  rw [← tensorPairing_rightMate f g]
  exact rightDualIso_natural _ hasRightDualTensor _ hasRightDualTensor (f ⊗ₘ g)

/-- Taking double duals of maps commutes with the EGNO tensor comparison. -/
theorem doubleDualTensor_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ((doubleDual C).map f ⊗ₘ (doubleDual C).map g) ≫ (doubleDualTensor A' B').hom =
      (doubleDualTensor A B).hom ≫ (doubleDual C).map (f ⊗ₘ g) := by
  have h := rightDualTensor_natural (gᘁ) (fᘁ)
  have hi : ((fᘁ)ᘁ ⊗ₘ (gᘁ)ᘁ) ≫ (rightDualTensorIso (B'ᘁ) (A'ᘁ)).inv =
      (rightDualTensorIso (Bᘁ) (Aᘁ)).inv ≫ (gᘁ ⊗ₘ fᘁ)ᘁ := by
    apply (cancel_mono (rightDualTensorIso (B'ᘁ) (A'ᘁ)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  have hr := congrArg rightAdjointMate (rightDualTensor_natural f g)
  simp only [comp_rightAdjointMate] at hr
  change ((fᘁ)ᘁ ⊗ₘ (gᘁ)ᘁ) ≫ (rightDualTensorIso (B'ᘁ) (A'ᘁ)).inv ≫
      (rightDualTensorIso A' B').homᘁ =
    ((rightDualTensorIso (Bᘁ) (Aᘁ)).inv ≫ (rightDualTensorIso A B).homᘁ) ≫ ((f ⊗ₘ g)ᘁ)ᘁ
  rw [← Category.assoc, hi, Category.assoc, Category.assoc, hr]

end CatLib.FusionCenter
