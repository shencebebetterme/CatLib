/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:43:59 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.TransportDiagram
public import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra

/-! # Change of coordinates on two and three fibers -/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Abelian C] [Linear k C] [Abelian D] [Linear k D]
    {F : C ⥤ ModuleCat.{w} k} {G : D ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)
    (E : C ≌ D) [E.functor.Monoidal]
    (i : F ≅ E.functor ⋙ G)

local notation "U" => E.functor
local notation "e" => AlgEquiv.toAlgHom (pullback k F G E i)

/-- The character depends only on the action on the fiber of the unit. -/
theorem pullback_quasiCounit (a : End G) :
    quasiCounit k F J (pullback k F G E i a) = quasiCounit k G K a := by
  let j := G.mapIso (εIso E.functor) ≪≫ i.symm.app (𝟙_ C)
  have h : j.hom ≫ (pullback k F G E i a).asHom.app (𝟙_ C) =
      a.asHom.app (𝟙_ D) ≫ j.hom := by
    change (G.map (εIso E.functor).hom ≫ i.inv.app (𝟙_ C)) ≫ _ =
      _ ≫ G.map (εIso E.functor).hom ≫ i.inv.app (𝟙_ C)
    erw [pullback_app, Category.assoc, i.inv_hom_id_app_assoc, a.asHom.naturality_assoc]
  let v := quasiUnitEquiv k G K 1
  have hv : j.hom.hom v ≠ 0 :=
    (map_ne_zero_iff _ j.toLinearEquiv.injective).mpr
      ((map_ne_zero_iff _ (quasiUnitEquiv k G K).injective).mpr one_ne_zero)
  apply smul_left_injective k hv
  dsimp only
  rw [← quasi_app_unit, ← map_smul, ← quasi_app_unit]
  exact congrArg (fun f => ModuleCat.Hom.hom f v) h

omit [MonoidalCategory C] [MonoidalCategory D] [Abelian C] [Linear k C]
  [Abelian D] [Linear k D] [E.functor.Monoidal] in
/-- Three copies of the intertwiner transport an arbitrary cubic tensor. -/
theorem pullback_triple {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)
    (t : End G ⊗[k] (End G ⊗[k] End G)) :
    (i.hom.app X ⊗ₘ (i.hom.app Y ⊗ₘ i.hom.app Z)).hom
      (TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z))
        (Algebra.TensorProduct.map e (Algebra.TensorProduct.map e e) t)) =
      TensorProduct.map (endEvaluation G ((U).obj X) ((i.hom.app X).hom x))
        (TensorProduct.map (endEvaluation G ((U).obj Y) ((i.hom.app Y).hom y))
          (endEvaluation G ((U).obj Z) ((i.hom.app Z).hom z))) t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact congrArg₂ (fun u v => u ⊗ₜ[k] v)
      (congrArg (fun f => ModuleCat.Hom.hom f x) (pullback_intertwine k F G E i a X))
      (pullback_tensor k F G E i y z b)

variable {J K E i} (h : TensorCompatible J K E i)
include h

theorem TensorCompatible.conjugation (a : End G) (X Y : C) :
    (J.tensorIso.app (X, Y)).hom ≫ (pullback k F G E i a).asHom.app (X ⊗ Y) ≫
      (J.tensorIso.app (X, Y)).inv ≫ (i.hom.app X ⊗ₘ i.hom.app Y) =
    (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (K.tensorIso.app ((U).obj X, (U).obj Y)).hom ≫
      a.asHom.app ((U).obj X ⊗ (U).obj Y) ≫ (K.tensorIso.app ((U).obj X, (U).obj Y)).inv := by
  apply (cancel_mono ((K.tensorIso.app ((U).obj X, (U).obj Y)).hom ≫ G.map (μ U X Y))).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← h X Y, Iso.inv_hom_id_assoc, pullback_intertwine, ← Category.assoc, h X Y]
  simp only [Category.assoc, a.asHom.naturality]
  rfl

variable [FiniteAbelianCategory k C] [FiniteAbelianCategory k D]

theorem TensorCompatible.comul (a : End G) :
    Algebra.TensorProduct.map e e (quasiComul k G K a) =
      quasiComul k F J (pullback k F G E i a) := by
  let := J.base.linear
  let := J.base.finite
  let := J.base.preservesFiniteLimits
  let := F.additive_of_preserves_binary_products
  refine tensor₂_ext k F fun X Y x y => ?_
  apply (i.app X ⊗ᵢ i.app Y).toLinearEquiv.injective
  change (i.hom.app X ⊗ₘ i.hom.app Y).hom _ = (i.hom.app X ⊗ₘ i.hom.app Y).hom _
  rw [pullback_tensor, quasiComul_apply, quasiComul_apply]
  exact congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[k] y)) (h.conjugation a X Y).symm

theorem TensorCompatible.associator_val :
    Algebra.TensorProduct.map e (Algebra.TensorProduct.map e e) (quasiAssociator k G K).val =
      (quasiAssociator k F J).val := by
  let := J.base.linear
  let := J.base.finite
  let := J.base.preservesFiniteLimits
  let := F.additive_of_preserves_binary_products
  refine tensor_ext k F fun X Y Z x y z => ?_
  apply (i.app X ⊗ᵢ (i.app Y ⊗ᵢ i.app Z)).toLinearEquiv.injective
  change (i.hom.app X ⊗ₘ (i.hom.app Y ⊗ₘ i.hom.app Z)).hom _ =
    (i.hom.app X ⊗ₘ (i.hom.app Y ⊗ₘ i.hom.app Z)).hom _
  rw [pullback_triple, quasiAssociator_apply, quasiAssociator_apply]
  exact congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[k] (y ⊗ₜ[k] z))) (h.associator X Y Z).symm

end CatLib.FiberEnd
