/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:29:47 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Quadruple
public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonComparisons
public import CatLib.HopfAlgebra.Quantum.QuasiHopf

/-! # Acting on the adjacent pairs of four fibers (EGNO 5.12.4) -/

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

open MonoidalPreadditive

variable (W X Y Z : C)

theorem tripleApp_add (a b : T₃) :
    (tripleEndAlgHom k F (a + b)).asHom.app (X, Y, Z) =
      (tripleEndAlgHom k F a).asHom.app (X, Y, Z) +
      (tripleEndAlgHom k F b).asHom.app (X, Y, Z) := by
  rw [map_add]
  rfl

theorem pairApp_add (a b : T₂) :
    (externalEndAlgHom k F F (a + b)).asHom.app (X, Y) =
      (externalEndAlgHom k F F a).asHom.app (X, Y) +
      (externalEndAlgHom k F F b).asHom.app (X, Y) := by
  rw [map_add]
  rfl

/-- Reduction to pure tensors in a right-associated triple product. -/
@[elab_as_elim] theorem triple_induction {P : T₃ → Prop} (t : T₃)
    (pure : ∀ a b c : H, P (a ⊗ₜ[k] (b ⊗ₜ[k] c))) (add : ∀ a b, P a → P b → P (a + b)) :
    P t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => exact add _ _ ha hb
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | tmul b c => exact pure a b c
    | add u v hu hv => rw [TensorProduct.tmul_add]; exact add _ _ hu hv

theorem quad_first (a : T₂) (b c : H) :
    quadApp k F W X Y Z (TensorProduct.assoc k H H T₂ (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
      (α_ (F.obj W) (F.obj X) (F.obj Y ⊗ F.obj Z)).inv ≫
        ((externalEndAlgHom k F F a).asHom.app (W, X) ⊗ₘ (b.asHom.app Y ⊗ₘ c.asHom.app Z)) ≫
      (α_ (F.obj W) (F.obj X) (F.obj Y ⊗ F.obj Z)).hom := by
  induction a using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.assoc_tmul, quadApp_pure, externalEndAlgHom_tmul_app,
      ← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  | add a b ha hb =>
    rw [TensorProduct.add_tmul, map_add, quadApp_add, ha, hb, pairApp_add, add_tensor,
      Preadditive.add_comp, Preadditive.comp_add]

theorem quad_middle (a : H) (b : T₂) (c : H) :
    quadApp k F W X Y Z (a ⊗ₜ[k] TensorProduct.assoc k H H H (b ⊗ₜ[k] c)) =
      a.asHom.app W ⊗ₘ ((α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        ((externalEndAlgHom k F F b).asHom.app (X, Y) ⊗ₘ c.asHom.app Z) ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom) := by
  induction b using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.assoc_tmul, quadApp_pure, externalEndAlgHom_tmul_app,
      ← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  | add b d hb hd =>
    rw [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, quadApp_add, hb, hd,
      pairApp_add, add_tensor, Preadditive.add_comp, Preadditive.comp_add, tensor_add]

theorem quad_last (a b : H) (c : T₂) :
    quadApp k F W X Y Z (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      a.asHom.app W ⊗ₘ (b.asHom.app X ⊗ₘ (externalEndAlgHom k F F c).asHom.app (Y, Z)) := by
  rw [quadApp_tmul, tripleEndAlgHom, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    externalEndAlgHom_tmul_app, AlgHom.id_apply]

variable [MonoidalCategory C] [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (J : QuasiFiberStructure k F)

theorem quasiComul_pair (a : H) :
    (externalEndAlgHom k F F (quasiComul k F J a)).asHom.app (X, Y) =
      (J.tensorIso.app (X, Y)).hom ≫ a.asHom.app (X ⊗ Y) ≫ (J.tensorIso.app (X, Y)).inv := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  change (externalEndAlgEquiv k F F (comulOfTensorIso k F J.tensorIso a)).asHom.app (X, Y) = _
  rw [external_comulOfTensorIso]
  rfl

end CatLib.FiberEnd
