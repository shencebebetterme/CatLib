/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:12:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.ChangeValues

/-! # Transport exchanges value endomorphisms with endomorphisms of the identity -/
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

theorem scalarR [IsIso a] (c : T.toFunctor ⟶ J) (f : J ⟶ J) :
    ∃ s : 𝟭 C ⟶ 𝟭 C, toRightIntegral r a c ≫ Functor.whiskerRight s K =
      toRightIntegral r a (c ≫ f) := by
  let z : K ⋙ postfixDual J ⟶ K ⋙ postfixDual J :=
    Functor.whiskerLeft (K ⋙ R C) (Functor.whiskerRight (NatTrans.op f) (L C).leftOp)
  let s := a ≫ z ≫ inv a
  have t : s ≫ a = a ≫ z := by simp [s]
  refine ⟨s,?_⟩
  ext X
  have q : s.app X ≫ a.app X = a.app X ≫ ᘁ(f.app ((K.obj X)ᘁ)) := NatTrans.congr_app t X
  refine ((toRightIntegral r a c).naturality (s.app X)).symm.trans ?_
  let Y := (K.obj X)ᘁ
  change T.map (s.app X) ≫ T.map (a.app X ≫ ᘁ(c.app Y)) ≫ r.app Y ≫ (rl (K.obj X)).inv =
    T.map (a.app X ≫ ᘁ(c.app Y ≫ f.app Y)) ≫ r.app Y ≫ (rl (K.obj X)).inv
  erw [← T.map_comp_assoc,← assoc (s.app X),q,assoc (a.app X),comp_leftAdjointMate]

theorem scalarL [IsIso b] (d : T.toFunctor ⟶ K) (f : K ⟶ K) :
    ∃ s : 𝟭 C ⟶ 𝟭 C, toLeftIntegral l b d ≫ Functor.whiskerRight s J =
      toLeftIntegral l b (d ≫ f) := by
  let z : J ⋙ prefixDual K ⟶ J ⋙ prefixDual K :=
    Functor.whiskerLeft (J ⋙ L C) (Functor.whiskerRight (NatTrans.op f) (R C).leftOp)
  let s := b ≫ z ≫ inv b
  have t : s ≫ b = b ≫ z := by simp [s]
  refine ⟨s,?_⟩
  ext Y
  have q : s.app Y ≫ b.app Y = b.app Y ≫ (f.app (ᘁ(J.obj Y)))ᘁ := NatTrans.congr_app t Y
  refine ((toLeftIntegral l b d).naturality (s.app Y)).symm.trans ?_
  let X := ᘁ(J.obj Y)
  change T.map (s.app Y) ≫ T.map (b.app Y ≫ (d.app X)ᘁ) ≫ l.app X ≫ (lr (J.obj Y)).inv =
    T.map (b.app Y ≫ (d.app X ≫ f.app X)ᘁ) ≫ l.app X ≫ (lr (J.obj Y)).inv
  erw [← T.map_comp_assoc,← assoc (s.app Y),q,assoc (b.app Y),comp_rightAdjointMate]

end CatLib.Bimonad.Integral
