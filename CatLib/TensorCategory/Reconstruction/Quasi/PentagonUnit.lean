/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:31:38 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonFactors

/-! # The two outer factors of the long pentagon path (EGNO 5.12.4) -/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)
local notation "H" => End F
local notation "T₂" => End F ⊗[k] End F
local notation "T₃" => End F ⊗[k] (End F ⊗[k] End F)
attribute [local instance] tripleRing tripleAlgebra

open QuasiBialgebra MonoidalPreadditive
variable (W X Y Z : C)

theorem quadApp_prepend (t : T₃) : quadApp k F W X Y Z ((1 : H) ⊗ₜ[k] t) =
    F.obj W ◁ (tripleEndAlgHom k F t).asHom.app (X, Y, Z) := by
  rw [quadApp_tmul, ← id_tensorHom]
  rfl

theorem quadApp_append (t : T₃) : quadApp k F W X Y Z (appendOne t) =
    (appendComparison k F W X Y Z).hom ≫
      ((tripleEndAlgHom k F t).asHom.app (W, X, Y) ▷ F.obj Z) ≫
    (appendComparison k F W X Y Z).inv := by
  unfold appendOne
  induction t using triple_induction k F with
  | add t u ht hu =>
    rw [TensorProduct.add_tmul, map_add, map_add, quadApp_add, ht, hu, tripleApp_add,
      add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  | pure a b c =>
    rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, quadApp_pure, tripleEndAlgHom_tmul_app]
    apply (cancel_mono (appendComparison k F W X Y Z).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (a.asHom.app W ⊗ₘ (b.asHom.app X ⊗ₘ (c.asHom.app Y ⊗ₘ 𝟙 (F.obj Z)))) ≫ _ = _
    simp only [appendComparison, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← Category.assoc, tensorHom_comp_whiskerLeft, associator_inv_naturality,
      ← whiskerLeft_comp_tensorHom, Category.assoc, associator_inv_naturality, tensorHom_id,
      Category.assoc]

end CatLib.FiberEnd
