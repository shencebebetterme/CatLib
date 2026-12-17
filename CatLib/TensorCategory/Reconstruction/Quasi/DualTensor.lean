/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:48:41 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.DualExact
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import Mathlib.LinearAlgebra.Contraction

/-! # Quasi-tensor comparison for the dual fibers (EGNO §5.13)

The linear dual of a tensor product reverses the order of the two factors,
as does the chosen dual in the source. Combining the two reversals with the
given comparison on F therefore gives an ordinary quasi-tensor structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] [Abelian C] [Linear k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
local notation "D" => quasiDual k F

/-- Identify the dual of the unit with the unit on each side. -/
def quasiDualUnitIso : 𝟙_ (ModuleCat k) ≅ (D).obj (𝟙_ C) :=
  let e := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  ((LinearMap.ringLmapEquivSelf k k k).symm.trans
    (F.mapIso e ≪≫ J.unitIso.symm).toLinearEquiv.dualMap).toModuleIso

/-- First reverse the tensor factors before passing to linear duals. -/
def reversedFiberIso (X Y : C) : F.obj ((X ⊗ Y)ᘁ) ≅ F.obj (Yᘁ) ⊗ F.obj (Xᘁ) :=
  F.mapIso (rightDualTensorIso X Y) ≪≫ (J.tensorIso.app (Yᘁ, Xᘁ)).symm

theorem reversedFiberIso_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map ((f ⊗ₘ g)ᘁ) ≫ (reversedFiberIso k F J X Y).hom =
      (reversedFiberIso k F J X' Y').hom ≫ (F.map (gᘁ) ⊗ₘ F.map (fᘁ)) := by
  simp only [reversedFiberIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← F.map_comp_assoc, FusionCenter.rightDualTensor_natural, F.map_comp, Category.assoc]
  have h := J.tensorIso.inv.naturality (X := (Y'ᘁ, X'ᘁ)) (Y := (Yᘁ, Xᘁ))
    (rightAdjointMate g, rightAdjointMate f)
  exact congrArg (F.map (rightDualTensorIso X' Y').hom ≫ ·) h

/-- Reverse the two dual spaces and transpose the previous identification. -/
def quasiDualTensorIso (X Y : C) : (D).obj X ⊗ (D).obj Y ≅ (D).obj (X ⊗ Y) := by
  let := J.base.finite
  exact ((TensorProduct.comm k (Module.Dual k (F.obj (Xᘁ))) (Module.Dual k (F.obj (Yᘁ)))).trans
    ((TensorProduct.dualDistribEquiv k (F.obj (Yᘁ)) (F.obj (Xᘁ))).trans
      (reversedFiberIso k F J X Y).toLinearEquiv.dualMap)).toModuleIso

/-- Naturality of the dual comparison follows by evaluating on tensor products. -/
theorem quasiDualTensorIso_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((D).map f ⊗ₘ (D).map g) ≫ (quasiDualTensorIso k F J X' Y').hom =
      (quasiDualTensorIso k F J X Y).hom ≫ (D).map (f ⊗ₘ g) := by
  let := J.base.finite
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun φ ψ => LinearMap.ext fun z => ?_
  let u : Module.Dual k (F.obj (Yᘁ) ⊗[k] F.obj (Xᘁ)) :=
    TensorProduct.dualDistribEquiv k (F.obj (Yᘁ)) (F.obj (Xᘁ)) (ψ ⊗ₜ[k] φ)
  have he : TensorProduct.dualDistribEquiv k (F.obj (Y'ᘁ)) (F.obj (X'ᘁ))
      ((F.map (gᘁ)).hom.dualMap ψ ⊗ₜ[k] (F.map (fᘁ)).hom.dualMap φ) =
      u ∘ₗ (F.map (gᘁ) ⊗ₘ F.map (fᘁ)).hom :=
    TensorProduct.ext' fun _ _ => rfl
  change TensorProduct.dualDistribEquiv k (F.obj (Y'ᘁ)) (F.obj (X'ᘁ))
      ((F.map (gᘁ)).hom.dualMap ψ ⊗ₜ[k] (F.map (fᘁ)).hom.dualMap φ)
      ((reversedFiberIso k F J X' Y').hom.hom z) =
    u ((F.map ((f ⊗ₘ g)ᘁ) ≫ (reversedFiberIso k F J X Y).hom).hom z)
  rw [he, reversedFiberIso_natural]
  rfl

variable [MonoidalPreadditive C] [MultiringCategory k C]

/-- The second quasi-fiber functor of EGNO §5.13, using EGNO left duals alone. -/
def quasiDualStructure : QuasiFiberStructure k (quasiDual k F) where
  base := quasiDualBase k F J.base
  unitIso := quasiDualUnitIso k F J
  tensorIso := NatIso.ofComponents (fun p => quasiDualTensorIso k F J p.1 p.2)
    (fun f => quasiDualTensorIso_natural k F J f.1 f.2)

end CatLib.FiberEnd
