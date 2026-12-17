/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:10:16 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.CenterLinear
public import CatLib.FusionCategory.Deligne.CenterMatrix
public import CatLib.FusionCategory.DeligneProduct
public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import CatLib.CategoryTheory.Monoidal.CenterOpposite

/-! # The central crossing of two pairs in the matrix Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.MatrixCrossing
open CategoryTheory MonoidalCategory TensorIdentityAut DeligneTensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Prod Classical
attribute [local instance] Abelian.hasFiniteBiproducts productBraiding fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem transport {A E : Type*} [Category* A] [Category* E]
    [MonoidalCategory A] [MonoidalCategory E] {F G : A ⥤ E} [F.Monoidal] [G.Monoidal]
    (e : F ≅ G) [e.hom.IsMonoidal] {X Y : A} (b : HalfBraiding (G.obj X))
    (f : X ⊗ Y ⟶ Y ⊗ X)
    (h : μ G X Y ≫ G.map f = (b.β (G.obj Y)).hom ≫ μ G Y X) :
    μ F X Y ≫ F.map f = ((transportHalfBraiding b (e.app X).symm).β (F.obj Y)).hom ≫
      μ F Y X := by
  apply (cancel_mono (e.hom.app (Y ⊗ X))).mp
  rw [Category.assoc,e.hom.naturality,← Category.assoc,NatTrans.IsMonoidal.tensor,
    Category.assoc,h,Category.assoc,NatTrans.IsMonoidal.tensor]
  simp only [transportHalfBraiding,Iso.trans_hom,whiskerRightIso_hom,whiskerLeftIso_hom,
    Iso.symm_hom,Iso.symm_inv,Iso.app_hom,Iso.app_inv,Category.assoc]
  rw [MonoidalCategory.tensorHom_def,Category.assoc,b.naturality_assoc,
    MonoidalCategory.tensorHom_def',Category.assoc,← whiskerLeft_comp_assoc]
  simp

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]

abbrev pair := LinearTensorProduct.centerExterior ℂ C D ⋙
  AdditiveEnvelope.centerEmbedding (LinearTensorProduct ℂ C D)

def half (X : Center C) (Y : Center D) : HalfBraiding ((ofFusion ℂ C D).tensor.obj.obj (X.1,Y.1)) :=
  transportHalfBraiding ((pair.obj (X,Y)).2) ((ofFusionExteriorIso ℂ C D).app (X.1,Y.1)).symm

theorem pure (X Z : Center C) (Y U : Center D) :
    μ (ofFusion ℂ C D).tensor.obj (X.1,Y.1) (Z.1,U.1) ≫ (ofFusion ℂ C D).tensor.obj.map ((X.2.β Z.1).hom ×ₘ (Y.2.β U.1).hom) =
      ((half X Y).β ((ofFusion ℂ C D).tensor.obj.obj (Z.1,U.1))).hom ≫ μ (ofFusion ℂ C D).tensor.obj (Z.1,U.1) (X.1,Y.1) := by
  let e := ofFusionExteriorIso ℂ C D
  let : e.hom.IsMonoidal := inferInstanceAs (ofMultifusionExteriorIso ℂ C D).symm.inv.IsMonoidal
  apply transport e (X := (X.1,Y.1)) (Y := (Z.1,U.1)) ((pair.obj (X,Y)).2)
  exact congrArg (fun f => f.f) (Functor.LaxBraided.braided (F := pair) (X,Y) (Z,U))

end CatLib.Frobenius.MatrixCrossing
