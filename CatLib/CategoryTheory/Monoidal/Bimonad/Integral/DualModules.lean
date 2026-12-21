/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:38:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Transpose

/-! # Duality of left and right Hopf modules -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

variable [RigidCategory T.Algebra]

def recoverR (M : RightModule T) : M ⟶ transposeL (transposeR M) :=
  ⟨(rl M.obj).hom,((pairR M).colinear (pairL (transposeR M))
    (g := 𝟙 (M.objᘁ)) (by erw [whiskerLeft_id,comp_id]; exact rl_cup M.obj)).mpr
    (by erw [id_comp,whiskerLeft_id,comp_id])⟩

def recoverL (M : LeftModule T) : M ⟶ transposeR (transposeL M) :=
  leftHom (lr (LeftModule.algebra T M)).hom
    (((pairR (transposeL M)).colinear (pairL M) (f := 𝟙 (ᘁ(LeftModule.algebra T M)))
      (by erw [id_whiskerRight,comp_id]; exact (lr_cup (LeftModule.algebra T M)).symm)).mp
      (by erw [id_comp,id_whiskerRight,comp_id]))

instance isoR (M : RightModule T) : IsIso (recoverR M) := by
  let : IsIso ((RightModule.forget T).map (recoverR M)) := (rl M.obj).isIso_hom
  exact isIso_of_reflects_iso _ (RightModule.forget T)

instance isoL (M : LeftModule T) : IsIso (recoverL M) := by
  let F := @RightModule.forget C _ (tensorReversal C) T (cop T)
  let : IsIso (F.map (recoverL M)) := (lr (LeftModule.algebra T M)).isIso_hom
  let : F.ReflectsIsomorphisms := by
    change (@RightModule.forget C _ (tensorReversal C) T (cop T)).ReflectsIsomorphisms
    infer_instance
  exact isIso_of_reflects_iso _ F

variable (T)

def doubleR : 𝟭 (RightModule T) ≅ dualR T ⋙ (dualL T).leftOp :=
  NatIso.ofComponents (fun M => @asIso _ _ _ _ (recoverR M) (isoR M))
    (fun f => RightModule.ext _ _ (rl_nat f.map))

def doubleL : 𝟭 (LeftModule T) ≅ dualL T ⋙ (dualR T).leftOp :=
  NatIso.ofComponents (fun M => @asIso _ _ _ _ (recoverL M) (isoL M))
    (fun f => left_ext (lr_nat (leftMap f)))

def equivalenceR : RightModule T ≌ (LeftModule T)ᵒᵖ :=
  CategoryTheory.Equivalence.mk (dualR T) (dualL T).leftOp (doubleR T)
    (NatIso.ofComponents (fun M => ((doubleL T).app M.unop).op)
      (fun f => Quiver.Hom.unop_inj ((doubleL T).hom.naturality f.unop).symm))

def equivalenceL : LeftModule T ≌ (RightModule T)ᵒᵖ :=
  CategoryTheory.Equivalence.mk (dualL T) (dualR T).leftOp (doubleL T)
    (NatIso.ofComponents (fun M => ((doubleR T).app M.unop).op)
      (fun f => Quiver.Hom.unop_inj ((doubleR T).hom.naturality f.unop).symm))

end CatLib.Bimonad.Integral
