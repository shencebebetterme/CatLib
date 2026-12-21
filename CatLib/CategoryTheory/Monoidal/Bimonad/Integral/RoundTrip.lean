/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:09:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Turn

/-! # Triangular identities for the two integral transports -/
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

variable (a : 𝟭 C ⟶ K ⋙ postfixDual J) (b : 𝟭 C ⟶ J ⋙ prefixDual K)

theorem transpose_right (c : T.toFunctor ⟶ J) (Y : C) :
    let Z := (K.obj Y)ᘁ
    T.map (((toRightIntegral r a c).app Y)ᘁ) ≫ l.app Y =
      c.app Z ≫ (lr (J.obj Z)).hom ≫ (a.app Y)ᘁ := by
  let Z := (K.obj Y)ᘁ
  let y := a.app Y ≫ ᘁ(c.app Z)
  change T.map ((T.map y ≫ r.app Z ≫ (rl (K.obj Y)).inv)ᘁ) ≫ _ = _
  erw [← assoc,comp_rightAdjointMate,triangleR,turnR l r y]
  unfold y
  erw [comp_rightAdjointMate,← assoc,← lr_nat,assoc]
  rfl

theorem transpose_left (d : T.toFunctor ⟶ K) (X : C) :
    let Z := ᘁ(J.obj X)
    T.map (ᘁ((toLeftIntegral l b d).app X)) ≫ r.app X =
      d.app Z ≫ (rl (K.obj Z)).hom ≫ ᘁ(b.app X) := by
  let Z := ᘁ(J.obj X)
  let x := b.app X ≫ (d.app Z)ᘁ
  change T.map (ᘁ(T.map x ≫ l.app Z ≫ (lr (J.obj X)).inv)) ≫ _ = _
  erw [← assoc,comp_leftAdjointMate,triangleL,turnL l r x]
  unfold x
  erw [comp_leftAdjointMate,← assoc,← rl_nat,assoc]
  rfl

theorem round_left (c : T.toFunctor ⟶ J)
    (h : ∀ Y, a.app (ᘁ(J.obj Y)) ≫ (ᘁ(J.map (b.app Y))) = 𝟙 _) :
    toLeftIntegral l b (toRightIntegral r a c) = c := by
  ext Y
  let X := ᘁ(J.obj Y)
  change T.map (b.app Y ≫ ((toRightIntegral r a c).app X)ᘁ) ≫ l.app X ≫ (lr (J.obj Y)).inv = _
  erw [T.map_comp,assoc,← assoc _ (l.app X),transpose_right,
    assoc (c.app _),assoc (lr _ |>.hom),← assoc (T.map _),c.naturality (b.app Y),
    assoc,← assoc (J.map _),lr_nat,assoc (lr _ |>.hom),← assoc _ ((a.app X)ᘁ),
    ← comp_rightAdjointMate,h,rightAdjointMate_id,id_comp,Iso.hom_inv_id,comp_id]
  rfl

theorem round_right (d : T.toFunctor ⟶ K)
    (h : ∀ X, b.app ((K.obj X)ᘁ) ≫ (K.map (a.app X))ᘁ = 𝟙 _) :
    toRightIntegral r a (toLeftIntegral l b d) = d := by
  ext X
  let Y := (K.obj X)ᘁ
  change T.map (a.app X ≫ ᘁ((toLeftIntegral l b d).app Y)) ≫ r.app Y ≫ (rl (K.obj X)).inv = _
  erw [T.map_comp,assoc,← assoc _ (r.app Y),transpose_left,
    assoc (d.app _),assoc (rl _ |>.hom),← assoc (T.map _),d.naturality (a.app X),
    assoc,← assoc (K.map _),rl_nat,assoc (rl _ |>.hom),← assoc _ (ᘁ(b.app Y)),
    ← comp_leftAdjointMate,h,leftAdjointMate_id,id_comp,Iso.hom_inv_id,comp_id]
  rfl

end CatLib.Bimonad.Integral
