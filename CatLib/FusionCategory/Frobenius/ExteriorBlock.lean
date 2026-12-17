/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:36:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProductDisk
public import CatLib.FusionCategory.Frobenius.DualDiskAction
public import CatLib.FusionCategory.Frobenius.FullFiber

/-! # Invariant tensors of an exterior word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiskMap
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid DeligneTensorProduct
open scoped CategoryTheory.Prod TensorProduct Classical
attribute [local instance] productBraiding Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    {I : Type*} (F : I → C) (G : I → D) {n : ℕ} (w : Fin n → I)

local notation "L" => LinearTensorProduct ℂ C D
local notation "P" => FusionProduct ℂ C D
local notation "J" => Mat_.embedding (LinearTensorProduct ℂ C D)
local notation "T" => LinearTensorProduct.exterior ℂ C D ⋙ Mat_.embedding (LinearTensorProduct ℂ C D)

def exteriorLabels (i : I) : P := (ofFusion ℂ C D).tensor.obj.obj (F i,G i)

def factors : word (exteriorLabels F G) w ≅ (T).obj (word F w,word G w) :=
  diskIso (T) F G (exteriorLabels F G) (fun i => (ofFusionExteriorIso ℂ C D).app (F i,G i)) w

def columns : DualBlock.space F w ⊗[ℂ] DualBlock.space G w ≃ₗ[ℂ]
    DualBlock.space (exteriorLabels F G) w :=
  let X : L := ⟨word F w,word G w⟩
  let e := LinearEquiv.ofBijective ((J).mapLinearMap ℂ (X := 𝟙_ L) (Y := X))
    ⟨(J).map_injective,(J).map_surjective⟩
  e ≪≫ₗ Linear.homCongr ℂ (Iso.refl _) (factors F G w).symm

theorem columns_apply (x : DualBlock.space F w) (y : DualBlock.space G w) :
    columns F G w (x ⊗ₜ[ℂ] y) = (T).map (x ×ₘ y) ≫ (factors F G w).inv := by
  change (𝟙 _ ≫ (T).map (x ×ₘ y)) ≫ _ = _
  rw [Category.id_comp,Iso.symm_hom]

variable [Fintype I]

theorem columns_action (b : stabilizer w)
    (z : DualBlock.space F w ⊗[ℂ] DualBlock.space G w) :
    columns F G w (TensorProduct.map (DualBlock.firstAction F w b)
      (DualBlock.firstAction G w b) z) =
      DualBlock.firstAction (exteriorLabels F G) w b (columns F G w z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    have h : (factors F G w).hom ≫
        (T).map (coloredMove F w b ×ₘ coloredMove G w b) =
        coloredMove (exteriorLabels F G) w b ≫ (factors F G w).hom :=
      disk_square (T) F G (exteriorLabels F G)
        (fun i => (ofFusionExteriorIso ℂ C D).app (F i,G i)) b.val b.property
    rw [TensorProduct.map_tmul,columns_apply,columns_apply]
    apply (cancel_mono (factors F G w).hom).mp
    change ((T).map ((x ×ₘ y) ≫ (coloredMove F w b ×ₘ coloredMove G w b)) ≫ _) ≫ _ =
      ((_ ≫ _) ≫ coloredMove (exteriorLabels F G) w b) ≫ _
    rw [Functor.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      Category.assoc,Category.assoc,← h,Iso.inv_hom_id_assoc]

end CatLib.Frobenius.DiskMap
