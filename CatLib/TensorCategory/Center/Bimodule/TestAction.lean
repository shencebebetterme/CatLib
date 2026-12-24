/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:14:00 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.TestProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Actions and invertibility of the extended free test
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

variable (P : Center (Modules A)) {X Y : C} {M N : Modules A}

@[reassoc] theorem test_left (X : C) :
    P.1.actLeft ▷ X ≫ test P X =
      (α_ A P.1.X X).hom ≫ A ◁ test P X ≫ freeLeft A (X ⊗ P.1.X) := by
  let j := freeBimodUnit A X
  apply (cancel_mono (evaluate P.1 j)).mp
  have l : (P.1 ⊗ freeBimod A X).actLeft ≫ swap P (freeBimod A X) =
      A ◁ swap P (freeBimod A X) ≫ (freeBimod A X ⊗ P.1).actLeft :=
    (P.2.β _).hom.left_act_hom
  rw [assoc, test_eval, assoc, assoc, ← evaluate_left, ← whiskerLeft_comp_assoc,
    test_eval, whiskerLeft_comp, whiskerLeft_comp]
  rw [assoc (A ◁ P.1.X ◁ j), assoc (A ◁ q _ _), ← l, left_assoc,
    associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc]

/-- Extend on the last algebra factor. This is the crossing on the
whole free bimodule under the two canonical identifications. -/
def extended (X : C) : (P.1.X ⊗ X) ⊗ A ⟶ A ⊗ (X ⊗ P.1.X) :=
  test P X ▷ A ≫ (α_ A (X ⊗ P.1.X) A).hom ≫ A ◁ (α_ X P.1.X A).hom ≫
    A ◁ X ◁ P.1.actRight

theorem extended_eval (f : X ⟶ N.X) :
    extended P X ≫ evaluate P.1 f =
      (α_ P.1.X X A).hom ≫ back N (rightLift N f) P.1 ≫ swap P N := by
  have r : (P.1 ⊗ N).actRight ≫ swap P N = swap P N ▷ A ≫ (N ⊗ P.1).actRight :=
    (P.2.β N).hom.right_act_hom
  simp only [extended, assoc]
  rw [← evaluate_right, ← comp_whiskerRight_assoc, test_eval,
    comp_whiskerRight, comp_whiskerRight, assoc, assoc, ← r, rightAct_assoc,
    associator_naturality_middle_assoc, back, rightLift, whiskerLeft_comp, assoc, assoc]

instance extended_iso (X : C) : IsIso (extended P X) := by
  let j := freeBimodUnit A X
  have : IsIso (extended P X ≫ evaluate P.1 j) := by
    rw [extended_eval]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (evaluate P.1 j)

end CatLib.BimoduleCenter
