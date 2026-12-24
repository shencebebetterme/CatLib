/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:08:59 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Quotient
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Free generators on one side of a bimodule

If extending a map by the right action is invertible, tensoring the
map with any bimodule and then balancing is invertible as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

open MonObj
variable (P : Modules A) {X : C} (i : X ⟶ P.X)

section
omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

def rightLift : X ⊗ A ⟶ P.X := i ▷ A ≫ P.actRight

@[reassoc] theorem rightLift_linear :
    right A X ≫ rightLift P i = rightLift P i ▷ A ≫ P.actRight := by
  rw [rightLift, right, assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    P.right_assoc, comp_whiskerRight]
  simp only [assoc, Iso.hom_inv_id_assoc]

@[reassoc] theorem rightLift_insert :
    insert A X ≫ rightLift P i = i := by
  rw [rightLift, ← assoc, insert_natural, assoc, Frobenius.Hochschild.insert, assoc, P.actRight_one,
    Iso.inv_hom_id, comp_id]

@[reassoc] theorem leftLift_insert :
    insertLeft A X ≫ leftLift A P i = i := by
  rw [leftLift, ← assoc, insertLeft_natural, assoc, insertLeft, assoc,
    P.one_actLeft, Iso.inv_hom_id, comp_id]

@[reassoc] theorem rightLift_map {Q : Modules A} (f : P ⟶ Q) :
    rightLift P i ≫ f.hom = rightLift Q (i ≫ f.hom) := by
  rw [rightLift, rightLift, assoc, f.right_act_hom, comp_whiskerRight, assoc]

@[reassoc] theorem leftLift_map {Q : Modules A} (f : P ⟶ Q) :
    leftLift A P i ≫ f.hom = leftLift A Q (i ≫ f.hom) := by
  rw [leftLift, leftLift, assoc, f.left_act_hom, whiskerLeft_comp, assoc]

end

variable (N : Modules A)

def front : X ⊗ N.X ⟶ (P ⊗ N).X := i ▷ N.X ≫ q P N

def back : N.X ⊗ X ⟶ (N ⊗ P).X := N.X ◁ i ≫ q N P

@[reassoc] theorem rightLift_q :
    rightLift P i ▷ N.X ≫ q P N =
      (α_ X A N.X).hom ≫ X ◁ N.actLeft ≫ front P i N := by
  rw [rightLift, comp_whiskerRight, assoc, balance, associator_naturality_left_assoc,
    front, whisker_exchange_assoc]

@[reassoc] theorem leftLift_q :
    N.X ◁ leftLift A P i ≫ q N P =
      (α_ N.X A X).inv ≫ N.actRight ▷ X ≫ back P i N := by
  rw [leftLift, whiskerLeft_comp, assoc, back, ← whisker_exchange_assoc,
    balance, ← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]

@[reassoc] theorem front_right :
    front P i N ▷ A ≫ (P ⊗ N).actRight =
      (α_ X N.X A).hom ≫ X ◁ N.actRight ≫ front P i N := by
  rw [front, comp_whiskerRight, assoc, rightAct, associator_naturality_left_assoc,
    whisker_exchange_assoc]

@[reassoc] theorem back_left :
    A ◁ back P i N ≫ (N ⊗ P).actLeft =
      (α_ A N.X X).inv ≫ N.actLeft ▷ X ≫ back P i N := by
  rw [back, whiskerLeft_comp, assoc, left, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]

end CatLib.BimoduleCenter
