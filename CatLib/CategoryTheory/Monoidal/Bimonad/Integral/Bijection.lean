/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:11:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Counit

/-! # The adjunction bijection for integrals -/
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

variable (e : postfixDual J ⋙ K ⟶ 𝟭 C)

def capL (X : C) : K.obj (ᘁ(J.obj X)) ⟶ ᘁX :=
  K.map (ᘁ(J.map (lr X).inv)) ≫ e.app (ᘁX)

theorem capL_nat (f : X ⟶ Y) :
    K.map (ᘁ(J.map f)) ≫ capL e X = capL e Y ≫ ᘁf := by
  have t : (lr X).inv ≫ f = (ᘁf)ᘁ ≫ (lr Y).inv := by
    rw [Iso.inv_comp_eq,← assoc,← lr_nat,assoc,Iso.hom_inv_id,comp_id]
  have n : K.map (ᘁ(J.map ((ᘁf)ᘁ))) ≫ e.app (ᘁX) = e.app (ᘁY) ≫ ᘁf :=
    e.naturality (ᘁf)
  unfold capL
  erw [← K.map_comp_assoc,← comp_leftAdjointMate,← J.map_comp,t,J.map_comp,
    comp_leftAdjointMate,K.map_comp,assoc,n,assoc]

def dualUnit : 𝟭 C ⟶ J ⋙ prefixDual K where
  app X := (lr X).hom ≫ (capL e X)ᘁ
  naturality {X Y} f := by
    change f ≫ (lr Y).hom ≫ (capL e Y)ᘁ =
      ((lr X).hom ≫ (capL e X)ᘁ) ≫ (K.map (ᘁ(J.map f)))ᘁ
    rw [← assoc,lr_nat,assoc,assoc,← comp_rightAdjointMate,← comp_rightAdjointMate,capL_nat]

theorem from_left (a : prefixDual K ⋙ J ⟶ 𝟭 C)
    (c : T.toFunctor ⟶ J) (h : Left T c) :
    Right T (toRightIntegral r (dualCounit a) c) :=
  transport_right r _ _ h

theorem from_right (d : T.toFunctor ⟶ K) (h : Right T d) :
    Left T (toLeftIntegral l (dualUnit e) d) :=
  transport_left l _ _ h

/-- Proposition 5.6(c). The inverse uses the adjunction unit in its original orientation. -/
def bijection (A : J ⊣ prefixDual K) :
    { c : T.toFunctor ⟶ J // Left T c } ≃ { d : T.toFunctor ⟶ K // Right T d } where
  toFun c := ⟨_,from_left r A.counit c.val c.property⟩
  invFun d := ⟨_,transport_left l A.unit d.val d.property⟩
  left_inv c := Subtype.ext (round_left l r _ _ c.val (adj_left A))
  right_inv d := Subtype.ext (round_right l r _ _ d.val (adj_right A))

end CatLib.Bimonad.Integral
