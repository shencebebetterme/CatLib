/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:20:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.DualCrossings

/-! # The explicit one-sided antipodes of a centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C} (P : Centralizer T.toFunctor)
local notation "F" => T.toFunctor
local notation "Z₀" => fun X => Universal.obj (P X)
variable [IsBimonad T]
open Bimonad
variable [RightRigidCategory C]
set_option maxHeartbeats 800000

section
variable [LeftRigidCategory C]
variable (s : RightAntipode T)

def actionR (X : C) : (Z₀) (((Z₀) X)ᘁ) ⟶ (((Z₀) X)ᘁ) :=
  (P _).desc (dualR s (P.freeFamily X))

theorem compatibleR (X : C) :
    Compatible P.oplaxMonad.toFunctor (P.mul X) (P.actionR s X) := by
  apply P.across_compatible
  intro A
  have e : (P (((Z₀) X)ᘁ)).part.post (P.actionR s X) =
      dualR s (P.freeFamily X) := (P (((Z₀) X)ᘁ)).equiv _ |>.apply_symm_apply _
  have t : (P ((Z₀) X)).part.post (P.mul X) = P.freeFamily X :=
    NatTrans.ext (funext (P.mul_spec X))
  rw [e,t]
  exact acrossR s (P.freeFamily X) (P.crossing_unit X) (P.crossing_tensor X) A

/-- The centralizer interchanges the two sides of the antipode. -/
def antipodeR : LeftAntipode P.oplaxMonad :=
  LeftAntipode.ofFree (fun X => P.actionR s X) (P.compatibleR s)

theorem antipodeR_spec (X A : C) :
    (P (((Z₀) X)ᘁ)).part.app A ≫ T.obj A ◁ (P.antipodeR s).app X =
      @rightAdjointMate C _ _ _ _ hasRightDualTensor hasRightDualTensor
        ((P X).part.app (ᘁ(T.obj A)) ≫ s.app A ▷ (Z₀) X) := by
  change _ ≫ _ ◁ (P.actionR s X ≫ ((P.unit X)ᘁ)) = _
  rw [whiskerLeft_comp,actionR,Universal.fac_assoc]
  change turnR (Y := (((Z₀) X)ᘁ)) (P.crossing X (ᘁ(T.obj A)) ≫ s.app A ▷ (Z₀) X) ≫ _ = _
  erw [turnR_input, P.unit_crossing_assoc]

end

section
variable [LeftRigidCategory C]
variable (s : LeftAntipode T)

def actionL (X : C) : (Z₀) (ᘁ((Z₀) X)) ⟶ (ᘁ((Z₀) X)) :=
  (P _).desc (dualL s (P.freeFamily X))

theorem compatibleL (X : C) :
    Compatible P.oplaxMonad.toFunctor (P.actionL s X) (P.mul X) := by
  apply P.across_compatible
  intro A
  have e : (P (ᘁ((Z₀) X))).part.post (P.actionL s X) =
      dualL s (P.freeFamily X) := (P (ᘁ((Z₀) X))).equiv _ |>.apply_symm_apply _
  have t : (P ((Z₀) X)).part.post (P.mul X) = P.freeFamily X :=
    NatTrans.ext (funext (P.mul_spec X))
  rw [e,t]
  exact acrossL s (P.freeFamily X) (P.crossing_unit X) (P.crossing_tensor X) A

/-- The centralizer interchanges the two sides of the antipode. -/
def antipodeL : RightAntipode P.oplaxMonad :=
  RightAntipode.ofFree (fun X => P.actionL s X) (P.compatibleL s)

theorem antipodeL_spec (X A : C) :
    (P (ᘁ((Z₀) X))).part.app A ≫ T.obj A ◁ (P.antipodeL s).app X =
      @leftAdjointMate C _ _ _ _ hasLeftDualTensor hasLeftDualTensor
        ((P X).part.app ((T.obj A)ᘁ) ≫ s.app A ▷ (Z₀) X) := by
  change _ ≫ _ ◁ (P.actionL s X ≫ (ᘁ(P.unit X))) = _
  rw [whiskerLeft_comp,actionL,Universal.fac_assoc]
  change turnL (Y := (ᘁ((Z₀) X))) (P.crossing X ((T.obj A)ᘁ) ≫ s.app A ▷ (Z₀) X) ≫ _ = _
  erw [turnL_input, P.unit_crossing_assoc]

end

end Centralizer
end CatLib.HopfDouble
