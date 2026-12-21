/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:07:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Apply

/-! # Transport of integrals along one antipode -/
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

def toRightIntegral (a : 𝟭 C ⟶ K ⋙ postfixDual J) (c : T.toFunctor ⟶ J) :
    T.toFunctor ⟶ K where
  app X := T.map (a.app X ≫ ᘁ(c.app ((K.obj X)ᘁ))) ≫ r.app ((K.obj X)ᘁ) ≫ (rl (K.obj X)).inv
  naturality {X Y} f := by
    have n : f ≫ a.app Y = a.app X ≫ ᘁ(J.map ((K.map f)ᘁ)) := a.naturality f
    have t : (ᘁ((K.map f)ᘁ)) ≫ (rl (K.obj Y)).inv = (rl (K.obj X)).inv ≫ K.map f := by
      rw [Iso.eq_inv_comp,← assoc,← rl_nat,assoc,Iso.hom_inv_id,comp_id]
    erw [← T.map_comp_assoc,← assoc f,n,assoc (a.app X),← comp_leftAdjointMate,
      ← c.naturality ((K.map f)ᘁ),comp_leftAdjointMate,← assoc (a.app X),
      T.map_comp,assoc,← assoc (T.map (ᘁ(T.map ((K.map f)ᘁ)))),r.natural,assoc,t]
    simp only [assoc]

def toLeftIntegral (b : 𝟭 C ⟶ J ⋙ prefixDual K) (d : T.toFunctor ⟶ K) :
    T.toFunctor ⟶ J where
  app Y := T.map (b.app Y ≫ (d.app (ᘁ(J.obj Y)))ᘁ) ≫ l.app (ᘁ(J.obj Y)) ≫ (lr (J.obj Y)).inv
  naturality {X Y} f := by
    have n : f ≫ b.app Y = b.app X ≫ (K.map (ᘁ(J.map f)))ᘁ := b.naturality f
    have t : (ᘁ(J.map f))ᘁ ≫ (lr (J.obj Y)).inv = (lr (J.obj X)).inv ≫ J.map f := by
      rw [Iso.eq_inv_comp,← assoc,← lr_nat,assoc,Iso.hom_inv_id,comp_id]
    erw [← T.map_comp_assoc,← assoc f,n,assoc (b.app X),← comp_rightAdjointMate,
      ← d.naturality (ᘁ(J.map f)),comp_rightAdjointMate,← assoc (b.app X),
      T.map_comp,assoc,← assoc (T.map ((T.map (ᘁ(J.map f)))ᘁ)),l.natural,assoc,t]
    simp only [assoc]

theorem transport_right (a : 𝟭 C ⟶ K ⋙ postfixDual J) (c : T.toFunctor ⟶ J) (h : Left T c) :
    Right T (toRightIntegral r a c) := by
  intro X
  let Y := (K.obj X)ᘁ
  have e := (test_left T (c.app Y)).mp (h Y)
  change IsRight T (T.map (a.app X ≫ ᘁ(c.app Y)) ≫ r.app Y ≫ (rl (K.obj X)).inv)
  rw [← assoc]
  refine post_right T (rl (K.obj X)).inv _ (evalR r (a.app X ≫ ᘁ(c.app Y)) ?_)
  rw [assoc,assoc,e]

theorem transport_left (b : 𝟭 C ⟶ J ⋙ prefixDual K) (d : T.toFunctor ⟶ K) (h : Right T d) :
    Left T (toLeftIntegral l b d) := by
  intro Y
  let X := ᘁ(J.obj Y)
  have e := (test_right T (d.app X)).mp (h X)
  change IsLeft T (T.map (b.app Y ≫ (d.app X)ᘁ) ≫ l.app X ≫ (lr (J.obj Y)).inv)
  rw [← assoc]
  refine post_left T (lr (J.obj Y)).inv _ (evalL l (b.app Y ≫ (d.app X)ᘁ) ?_)
  rw [assoc,assoc,e]

end CatLib.Bimonad.Integral
