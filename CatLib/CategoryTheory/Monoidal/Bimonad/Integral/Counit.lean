/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:10:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.RoundTrip

/-! # The dual of the counit and its two triangles -/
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

variable (e : prefixDual K ⋙ J ⟶ 𝟭 C)

def capR (X : C) : J.obj ((K.obj X)ᘁ) ⟶ Xᘁ :=
  J.map ((K.map (rl X).inv)ᘁ) ≫ e.app (Xᘁ)

theorem cap_nat (f : X ⟶ Y) :
    J.map ((K.map f)ᘁ) ≫ capR e X = capR e Y ≫ fᘁ := by
  have t : (rl X).inv ≫ f = (ᘁ(fᘁ)) ≫ (rl Y).inv := by
    rw [Iso.inv_comp_eq,← assoc,← rl_nat,assoc,Iso.hom_inv_id,comp_id]
  have n : J.map ((K.map (ᘁ(fᘁ)))ᘁ) ≫ e.app (Xᘁ) = e.app (Yᘁ) ≫ fᘁ :=
    e.naturality (fᘁ)
  unfold capR
  erw [← J.map_comp_assoc,← comp_rightAdjointMate,← K.map_comp,t,K.map_comp,
    comp_rightAdjointMate,J.map_comp,assoc,n,assoc]

def dualCounit : 𝟭 C ⟶ K ⋙ postfixDual J where
  app X := (rl X).hom ≫ ᘁ(capR e X)
  naturality {X Y} f := by
    change f ≫ (rl Y).hom ≫ (ᘁ(capR e Y)) =
      ((rl X).hom ≫ ᘁ(capR e X)) ≫ ᘁ(J.map ((K.map f)ᘁ))
    rw [← assoc,rl_nat,assoc,assoc,← comp_leftAdjointMate,← comp_leftAdjointMate,cap_nat]

variable (A : J ⊣ prefixDual K)

theorem triangleL_inv (Z : C) : (ᘁ((lr Z).hom)) = (rl (ᘁZ)).inv := by
  apply (cancel_epi (rl (ᘁZ)).hom).mp
  rw [Iso.hom_inv_id,← triangleL,← comp_leftAdjointMate,Iso.hom_inv_id,leftAdjointMate_id]

theorem cap_triangle (Y : C) :
    J.map (A.unit.app Y) ≫ capR A.counit (ᘁ(J.obj Y)) = (lr (J.obj Y)).hom := by
  let t := (lr (J.obj Y)).hom
  have n : J.map ((K.map (ᘁt))ᘁ) ≫ A.counit.app ((ᘁ(J.obj Y))ᘁ) =
      A.counit.app (J.obj Y) ≫ t := A.counit.naturality t
  unfold capR
  erw [← triangleL_inv,n,← assoc,A.left_triangle_components,id_comp]

theorem adj_left (Y : C) :
    (dualCounit A.counit).app (ᘁ(J.obj Y)) ≫ (ᘁ(J.map (A.unit.app Y))) = 𝟙 _ := by
  change ((rl (ᘁ(J.obj Y))).hom ≫ ᘁ(capR A.counit (ᘁ(J.obj Y)))) ≫ _ = _
  erw [assoc,← comp_leftAdjointMate,cap_triangle,triangleL_inv,Iso.hom_inv_id]
  rfl

theorem adj_right (X : C) :
    A.unit.app ((K.obj X)ᘁ) ≫ (K.map ((dualCounit A.counit).app X))ᘁ = 𝟙 _ := by
  have t : A.unit.app ((K.obj X)ᘁ) ≫ (K.map (ᘁ(capR A.counit X)))ᘁ =
      (K.map (rl X).inv)ᘁ :=
    (A.homEquiv ((K.obj X)ᘁ) (Xᘁ)).apply_symm_apply ((K.map (rl X).inv)ᘁ)
  change _ ≫ (K.map ((rl X).hom ≫ ᘁ(capR A.counit X)))ᘁ = _
  erw [K.map_comp,comp_rightAdjointMate,← assoc,t,← comp_rightAdjointMate,
    ← K.map_comp,Iso.hom_inv_id,K.map_id,rightAdjointMate_id]
  rfl

end CatLib.Bimonad.Integral
