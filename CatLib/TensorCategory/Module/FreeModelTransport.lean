/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:02:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreePresentation
public import CatLib.TensorCategory.Module.LineatorTransport

/-! # Transporting generators of free module categories -/

@[expose] public section
noncomputable section
namespace CatLib.FreeModulePresentation
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {D M W Y : Type*} [Category* D] [MonoidalCategory D]
    [Category* M] [Category* W] [Category* Y]
    [MonoidalLeftAction D W] [MonoidalLeftAction D Y]
    (I : M ⥤ W) (J : M ⥤ Y) (F : W ⥤ Y) [F.LeftLinear D]
    (w : I ⋙ F ≅ J)

variable (D) in
/-- The action on the generating family commutes with any module
functor that carries one marking to the other. -/
def transportPair : pair D I ⋙ F ≅ pair D J := by
  refine NatIso.ofComponents (fun p => (μₗIso F p.1 (I.obj p.2)).symm ≪≫
    (actionLeft Y p.1).mapIso (w.app p.2)) ?_
  rintro ⟨X,m⟩ ⟨Z,n⟩ ⟨g,h⟩
  apply (cancel_epi (μₗ F X (I.obj m))).mp
  change μₗ F X (I.obj m) ≫ F.map (g ⊙ₗₘ I.map h) ≫
    (μₗIso F Z (I.obj n)).inv ≫ Z ⊴ₗ w.hom.app n =
    μₗ F X (I.obj m) ≫ ((μₗIso F X (I.obj m)).inv ≫ X ⊴ₗ w.hom.app m) ≫ (g ⊙ₗₘ J.map h)
  rw [actionHom_def,F.map_comp,Category.assoc,← μₗ_naturality_left_assoc,
    ← μₗ_naturality_right_assoc,Category.assoc (μₗIso F X _).inv]
  erw [(μₗIso F Z (I.obj n)).hom_inv_id_assoc,(μₗIso F X (I.obj m)).hom_inv_id_assoc,
    ← actionHomRight_comp,w.hom.naturality h,
    actionHom_def,actionHomRight_comp,← action_exchange_assoc]

end CatLib.FreeModulePresentation
