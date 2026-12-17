/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:30:45 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonFactors

/-! # The three iterated coproducts in the pentagon (EGNO 5.12.4)

Split one factor of a three-tensor by Δ. Its action on four fibers
is the action on the corresponding three objects, transported along J.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k)
local notation "H" => End F
local notation "T₂" => End F ⊗[k] End F
local notation "T₃" => End F ⊗[k] (End F ⊗[k] End F)
attribute [local instance] tripleRing tripleAlgebra

open QuasiBialgebra MonoidalPreadditive
variable (W X Y Z : C)
variable [FiniteAbelianCategory k C] (J : QuasiFiberStructure k F)
local notation "δ" => AlgHom.toLinearMap (quasiComul k F J)

theorem quadApp_deltaFirst (t : T₃) :
    quadApp k F W X Y Z (deltaFirst δ t) =
      (firstComparison k F J W X Y Z).hom ≫
      (tripleEndAlgHom k F t).asHom.app (W ⊗ X, Y, Z) ≫
      (firstComparison k F J W X Y Z).inv := by
  unfold deltaFirst
  induction t using triple_induction k F with
  | add t u ht hu =>
    rw [map_add, map_add, quadApp_add, ht, hu, tripleApp_add,
      Preadditive.add_comp, Preadditive.comp_add]
  | pure a b c =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, quad_first, quasiComul_pair,
      tripleEndAlgHom_tmul_app]
    simp only [firstComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, tensorHom_comp_whiskerRight_assoc,
      whiskerRight_comp_tensorHom_assoc]

theorem quadApp_deltaMiddle (t : T₃) :
    quadApp k F W X Y Z (deltaMiddle δ t) =
      (middleComparison k F J W X Y Z).hom ≫
      (tripleEndAlgHom k F t).asHom.app (W, X ⊗ Y, Z) ≫
      (middleComparison k F J W X Y Z).inv := by
  unfold deltaMiddle
  induction t using triple_induction k F with
  | add t u ht hu =>
    rw [map_add, quadApp_add, ht, hu, tripleApp_add, Preadditive.add_comp, Preadditive.comp_add]
  | pure a b c =>
    rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, quad_middle, quasiComul_pair, tripleEndAlgHom_tmul_app]
    simp only [middleComparison, whiskerLeftIso_hom, whiskerLeftIso_inv, tensorHom_comp_whiskerLeft,
      whiskerLeft_comp_tensorHom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, tensorHom_comp_whiskerRight_assoc,
      whiskerRight_comp_tensorHom_assoc]

theorem quadApp_deltaLast (t : T₃) :
    quadApp k F W X Y Z (((δ).lTensor H).lTensor H t) =
      (lastComparison k F J W X Y Z).hom ≫
      (tripleEndAlgHom k F t).asHom.app (W, X, Y ⊗ Z) ≫
      (lastComparison k F J W X Y Z).inv := by
  induction t using triple_induction k F with
  | add t u ht hu =>
    rw [map_add, quadApp_add, ht, hu, tripleApp_add, Preadditive.add_comp, Preadditive.comp_add]
  | pure a b c =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, quad_last,
      quasiComul_pair, tripleEndAlgHom_tmul_app]
    simp only [lastComparison, whiskerLeftIso_hom, whiskerLeftIso_inv,
      tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom]

end CatLib.FiberEnd
