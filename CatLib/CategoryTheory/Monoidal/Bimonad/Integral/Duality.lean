/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:35:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Colinear

/-! # Opposite equivalences using the chosen duals in both directions -/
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
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

variable (C) [RigidCategory C]

def R : C ⥤ Cᵒᵖ where
  obj X := op (Xᘁ)
  map f := (fᘁ).op
  map_id _ := by simp
  map_comp f g := by simp [comp_rightAdjointMate]

def L : C ⥤ Cᵒᵖ where
  obj X := op (ᘁX)
  map f := (ᘁf).op
  map_id _ := by simp
  map_comp f g := by simp [comp_leftAdjointMate]

variable {C}

def rl (X : C) : X ≅ ᘁ(Xᘁ) :=
  leftDualIso (RightRigidCategory.rightDual X).exact
    (LeftRigidCategory.leftDual (Xᘁ)).exact

def lr (X : C) : X ≅ (ᘁX)ᘁ :=
  rightDualIso (LeftRigidCategory.leftDual X).exact
    (RightRigidCategory.rightDual (ᘁX)).exact

theorem rl_cup (X : C) :
    η_ X (Xᘁ) ≫ (rl X).hom ▷ (Xᘁ) = η_ (ᘁ(Xᘁ)) (Xᘁ) := by
  have h := @coevaluation_comp_leftAdjointMate C _ _ (Xᘁ) (Xᘁ)
    (LeftRigidCategory.leftDual (Xᘁ))
    (@HasLeftDual.mk _ _ _ _ X (RightRigidCategory.rightDual X).exact) (𝟙 _)
  rw [whiskerLeft_id,comp_id] at h
  exact h

theorem lr_cup (X : C) :
    η_ (ᘁX) X ≫ (ᘁX) ◁ (lr X).hom = η_ (ᘁX) ((ᘁX)ᘁ) := by
  have h := @coevaluation_comp_rightAdjointMate C _ _ (ᘁX) (ᘁX)
    (RightRigidCategory.rightDual (ᘁX))
    (@HasRightDual.mk _ _ _ _ X (LeftRigidCategory.leftDual X).exact) (𝟙 _)
  rw [id_whiskerRight,comp_id] at h
  exact h

theorem rl_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ (rl Y).hom = (rl X).hom ≫ ᘁ(fᘁ) := by
  apply cupLeft (Y := Xᘁ)
  rw [comp_whiskerRight,comp_whiskerRight,← assoc,← coevaluation_comp_rightAdjointMate,
    assoc,whisker_exchange,← assoc,rl_cup,← assoc,rl_cup,coevaluation_comp_leftAdjointMate]

theorem lr_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ (lr Y).hom = (lr X).hom ≫ (ᘁf)ᘁ := by
  apply cupRight (X := ᘁX)
  rw [whiskerLeft_comp,whiskerLeft_comp,← assoc,← coevaluation_comp_leftAdjointMate,
    assoc,← whisker_exchange,← assoc,lr_cup,← assoc,lr_cup,coevaluation_comp_rightAdjointMate]

variable (C)

def rightEquiv : C ≌ Cᵒᵖ :=
  CategoryTheory.Equivalence.mk (R C) (L C).leftOp
    (NatIso.ofComponents rl (fun f => rl_nat f))
    (NatIso.ofComponents (fun X => (lr X.unop).op) (by
      intro X Y f
      apply Quiver.Hom.unop_inj
      exact (lr_nat f.unop).symm))

def leftEquiv : C ≌ Cᵒᵖ :=
  CategoryTheory.Equivalence.mk (L C) (R C).leftOp
    (NatIso.ofComponents lr (fun f => lr_nat f))
    (NatIso.ofComponents (fun X => (rl X.unop).op) (by
      intro X Y f
      apply Quiver.Hom.unop_inj
      exact (rl_nat f.unop).symm))

end CatLib.Bimonad.Integral
