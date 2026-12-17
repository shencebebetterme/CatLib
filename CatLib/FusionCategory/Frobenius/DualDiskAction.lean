/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:33:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DualDisk
public import CatLib.FusionCategory.Frobenius.AdjointTrace
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # Disk coordinates for the conjugation block

Identify the invariant tensors of the dual word in the reverse
braiding with the contragredient space. Tensoring the identification
with the original action yields conjugation on the entire endomorphism
space, including when the block is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DualBlock
open CategoryTheory MonoidalCategory Limits ArtinBraid FusionCenter Semisimple ColoredBraid
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]

attribute [local instance 2000] RightRigidCategory.rightDual

def mate (X Y : C) : (X ⟶ Y) ≃ₗ[ℂ] ((Yᘁ : C) ⟶ (Xᘁ : C)) :=
  { rightAdjointMateEquiv X Y with
    map_add' := by
      intro f g
      change rightAdjointMateEquiv X Y (f+g) = rightAdjointMateEquiv X Y f + rightAdjointMateEquiv X Y g
      rw [rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply]
      simp [rightAdjointMate,Preadditive.add_comp,Preadditive.comp_add]
    map_smul' := by
      intro t f
      change rightAdjointMateEquiv X Y (t • f) = t • rightAdjointMateEquiv X Y f
      rw [rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply]
      simp [rightAdjointMate,Linear.smul_comp,Linear.comp_smul] }

variable [BraidedCategory C] {n : ℕ} (F : I → C) [HasBiproduct F]
    [HasBiproduct (labels F)] (w : Fin n → I)

abbrev space := (𝟙_ C ⟶ word F w)
abbrev firstAction := multiplicityAction w ℂ F (𝟙_ C)
abbrev secondAction := @multiplicityAction I n w ℂ _ C _ _ (reverseBraiding C)
  (labels F) _ (𝟙_ C)

def rowToColumn : (word F w ⟶ 𝟙_ C) ≃ₗ[ℂ] space (labels F) w :=
  mate (word F w) (𝟙_ C) ≪≫ₗ Linear.homCongr ℂ unitRightDual (comparison F w)

omit [HasBiproduct F] [HasBiproduct (labels F)] in
theorem rowToColumn_apply (g : word F w ⟶ 𝟙_ C) :
    rowToColumn F w g = unitRightDual.inv ≫ gᘁ ≫ (comparison F w).hom := by
  change (unitRightDual.inv ≫ rightAdjointMateEquiv _ _ g) ≫ _ = _
  rw [rightAdjointMateEquiv_apply,Category.assoc]

theorem rowToColumn_action (b : stabilizer w) (g : word F w ⟶ 𝟙_ C) :
    secondAction F w b (rowToColumn F w g) =
      rowToColumn F w (coloredMove F w b⁻¹ ≫ g) := by
  have h := compatible F b.val b.property
  unfold Compatible at h
  change rowToColumn F w g ≫ second F w w b.val = _
  rw [rowToColumn_apply,rowToColumn_apply,comp_rightAdjointMate,Category.assoc,Category.assoc]
  have e : rightAdjointMate (coloredMove F w b⁻¹) ≫ (comparison F w).hom =
      (comparison F w).hom ≫ second F w w b.val := by
    calc
      _ = rightAdjointMate (coloredMove F w b⁻¹) ≫ rightAdjointMate (block F w w b.val) ≫
            (comparison F w).hom ≫ second F w w b.val := by rw [h]
      _ = _ := by
        rw [← Category.assoc,← comp_rightAdjointMate,coloredMove_eq_block,
          Subgroup.coe_inv,block_inverse F b.property]
        simp
  simp only [Category.assoc,e]

def toDual : space (labels F) w ≃ₗ[ℂ] Module.Dual ℂ (space F w) := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  exact (rowToColumn F w).symm ≪≫ₗ simplePairingEquiv ℂ (𝟙_ C) (word F w)

theorem toDual_action (b : stabilizer w) (y : space (labels F) w) (v : space F w) :
    toDual F w (secondAction F w b y) v = toDual F w y (firstAction F w b⁻¹ v) := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨g,rfl⟩ := (rowToColumn F w).surjective y
  rw [rowToColumn_action]
  simp only [toDual,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change simpleScalar ℂ (𝟙_ C) (v ≫ coloredMove F w b⁻¹ ≫ g) =
    simpleScalar ℂ (𝟙_ C) ((v ≫ coloredMove F w b⁻¹) ≫ g)
  rw [Category.assoc]

def endEquiv : space F w ⊗[ℂ] space (labels F) w ≃ₗ[ℂ] Module.End ℂ (space F w) :=
  TensorProduct.comm ℂ _ _ ≪≫ₗ TensorProduct.congr (toDual F w) (LinearEquiv.refl ℂ _) ≪≫ₗ
    dualTensorHomEquiv ℂ _ _

theorem endEquiv_action (b : stabilizer w) (z : space F w ⊗[ℂ] space (labels F) w) :
    endEquiv F w (TensorProduct.map (firstAction F w b) (secondAction F w b) z) =
      (blockEquiv (firstAction F w) b).conj (endEquiv F w z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    apply LinearMap.ext
    intro v
    change toDual F w (secondAction F w b y) v • firstAction F w b x =
      firstAction F w b (toDual F w y (firstAction F w b⁻¹ v) • x)
    rw [toDual_action,map_smul]

end CatLib.Frobenius.DualBlock
