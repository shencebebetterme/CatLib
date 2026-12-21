/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:08:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Transport

/-! # Turning the free algebra pairing twice -/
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

variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T)
variable {X Y : C}

variable {J K : C ⥤ C}

open MonadAlgebras

theorem triangleR (Z : C) : ((rl Z).inv)ᘁ = (lr (Zᘁ)).hom := by
  apply cupRight (X := ᘁ(Zᘁ))
  rw [lr_cup,← rl_cup Z,assoc,← whisker_exchange,← assoc,coevaluation_comp_rightAdjointMate]
  rw [assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,comp_id]

theorem triangleL (Z : C) : (ᘁ((lr Z).inv)) = (rl (ᘁZ)).hom := by
  apply cupLeft (Y := (ᘁZ)ᘁ)
  rw [rl_cup,← lr_cup Z,assoc,whisker_exchange,← assoc,coevaluation_comp_leftAdjointMate]
  rw [assoc,← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,comp_id]

theorem turnR (y : X ⟶ ᘁ(T.obj Y)) :
    T.map ((lr Y).hom ≫ (T.map y ≫ r.app Y)ᘁ) ≫ l.app X =
      (lr (T.obj Y)).hom ≫ yᘁ := by
  let := preferred l r
  let F := (freeEquiv X (ᘁ(T.free.obj Y))).symm y
  let G : T.free.obj Y ⟶ (T.free.obj X)ᘁ := (lr (T.free.obj Y)).hom ≫ Fᘁ
  have t : F.f ≫ (ᘁ(T.η.app Y)) = T.map y ≫ r.app Y := by
    change (T.map y ≫ r.action (T.free.obj Y)) ≫ _ = _
    rw [assoc,r.recover]
  have u : T.η.app Y ≫ G.f = (lr Y).hom ≫ (T.map y ≫ r.app Y)ᘁ := by
    change T.η.app Y ≫ (lr (T.obj Y)).hom ≫ F.fᘁ = _
    erw [← assoc,lr_nat,assoc,← comp_rightAdjointMate,t]
    rfl
  have w : T.map (T.η.app Y ≫ G.f) ≫ l.action (T.free.obj X) = G.f :=
    congrArg (fun f => f.f) ((freeEquiv Y ((T.free.obj X)ᘁ)).symm_apply_apply G)
  have e : T.η.app X ≫ F.f = y := (freeEquiv X (ᘁ(T.free.obj Y))).apply_symm_apply y
  rw [← u,← l.recover,← assoc,w]
  change ((lr (T.obj Y)).hom ≫ F.fᘁ) ≫ _ = _
  erw [assoc,← comp_rightAdjointMate,e]

theorem turnL (x : Y ⟶ (T.obj X)ᘁ) :
    T.map ((rl X).hom ≫ ᘁ(T.map x ≫ l.app X)) ≫ r.app Y =
      (rl (T.obj X)).hom ≫ ᘁx := by
  let := preferred l r
  let F := (freeEquiv Y ((T.free.obj X)ᘁ)).symm x
  let G : T.free.obj X ⟶ ᘁ(T.free.obj Y) := (rl (T.free.obj X)).hom ≫ ᘁF
  have t : F.f ≫ (T.η.app X)ᘁ = T.map x ≫ l.app X := by
    change (T.map x ≫ l.action (T.free.obj X)) ≫ _ = _
    rw [assoc,l.recover]
  have u : T.η.app X ≫ G.f = (rl X).hom ≫ ᘁ(T.map x ≫ l.app X) := by
    change T.η.app X ≫ (rl (T.obj X)).hom ≫ (ᘁF.f) = _
    erw [← assoc,rl_nat,assoc,← comp_leftAdjointMate,t]
    rfl
  have w : T.map (T.η.app X ≫ G.f) ≫ r.action (T.free.obj Y) = G.f :=
    congrArg (fun f => f.f) ((freeEquiv X (ᘁ(T.free.obj Y))).symm_apply_apply G)
  have e : T.η.app Y ≫ F.f = x := (freeEquiv Y ((T.free.obj X)ᘁ)).apply_symm_apply x
  rw [← u,← r.recover,← assoc,w]
  change ((rl (T.obj X)).hom ≫ ᘁF.f) ≫ _ = _
  erw [assoc,← comp_leftAdjointMate,e]

end CatLib.Bimonad.Integral
