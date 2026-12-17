/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:23:49 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockUnitAction
import all CatLib.TensorCategory.Pivotal.PivotalTensor

/-! # The trace of a tensor product at an endpoint

The inner trace acts from the right on the outer strand. Each nonzero
block therefore measures the inner trace at its right endpoint.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.BlockMorita
open FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [MultifusionCategory k C]

omit [IsAlgClosed k] in
theorem leftQuantumTrace_tensor_of_right_action {X Y : C}
    (x : X ⟶ ((Xᘁ : C)ᘁ : C)) (y : Y ⟶ ((Yᘁ : C)ᘁ : C)) (c : k)
    (hy : rightUnitAction (leftQuantumTrace y).asHom X = c • 𝟙 X) :
    (leftQuantumTrace ((x ⊗ₘ y) ≫ (doubleDualTensor X Y).hom)).asHom = c • (leftQuantumTrace x).asHom := by
  let evY := ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)
  let evX := ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  rw [pivotalTensorClosure x y]
  calc
    _ = η_ X (Xᘁ) ⊗≫ (X ◁ η_ Y (Yᘁ)) ▷ (Xᘁ : C) ⊗≫
        (X ◁ (y ▷ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
        (x ▷ (((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ≫ ((Xᘁ : C)ᘁ : C) ◁ evY) ▷ (Xᘁ : C) ⊗≫ evX := by
      change (η_ X (Xᘁ) ⊗≫ (X ◁ η_ Y (Yᘁ)) ▷ (Xᘁ : C) ⊗≫
          𝟙 ((X ⊗ Y) ⊗ (Yᘁ : C) ⊗ (Xᘁ : C))) ≫ (x ⊗ₘ y) ▷ _ ≫
          (𝟙 ((((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) ⊗ (Yᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            ((Xᘁ : C)ᘁ : C) ◁ (evY ▷ (Xᘁ : C)) ⊗≫ evX) = _
      rw [tensorHom_def']
      monoidal
    _ = η_ X (Xᘁ) ≫ ((ρ_ X).inv ≫ X ◁ (η_ Y (Yᘁ) ≫ y ▷ (Yᘁ : C) ≫ evY) ≫
        (ρ_ X).hom) ▷ (Xᘁ : C) ≫ x ▷ (Xᘁ : C) ≫ evX := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [show (ρ_ X).inv ≫ X ◁ (η_ Y (Yᘁ) ≫ y ▷ (Yᘁ : C) ≫ evY) ≫ (ρ_ X).hom = c • 𝟙 X from hy]
      simp [Linear.smul_comp, Linear.comp_smul]
      rfl

end CatLib.BlockMorita
