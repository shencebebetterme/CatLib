/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:11:14 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.FreeProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Evaluation on generators of a free bimodule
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

variable (A) {X : C}

section
omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

theorem free_left (X : C) :
    leftLift A (freeBimod A X) (freeBimodUnit A X) = Frobenius.Hochschild.insert A (A ⊗ X) := by
  have h := insert_linear A (𝟙 (freeBimod A X))
  change freeLeft A X ≫ insert A (A ⊗ X) ≫ 𝟙 _ =
    A ◁ (insert A (A ⊗ X) ≫ 𝟙 _) ≫ (freeBimod A X).actLeft at h
  rw [comp_id] at h
  rw [leftLift, freeBimodUnit, whiskerLeft_comp, assoc, ← h, ← assoc, freeLeft_insert, id_comp]

theorem free_right (X : C) :
    rightLift (freeBimod A X) (freeBimodUnit A X) = insertLeft A X ▷ A := by
  rw [rightLift, freeBimodUnit, comp_whiskerRight, assoc]
  change _ ≫ Frobenius.Hochschild.insert A (A ⊗ X) ▷ A ≫ right A (A ⊗ X) = _
  rw [insert_right, comp_id]

instance free_left_iso (X : C) :
    IsIso (rightLift (freeBimod A X) (leftLift A (freeBimod A X) (freeBimodUnit A X))) := by
  rw [free_left, rightLift]
  change IsIso (Frobenius.Hochschild.insert A (A ⊗ X) ▷ A ≫ right A (A ⊗ X))
  rw [insert_right]
  infer_instance

theorem free_right_ext (X : C) :
    leftLift A (freeBimod A X) (rightLift (freeBimod A X) (freeBimodUnit A X)) =
      (α_ A X A).inv := by
  rw [free_right, leftLift]
  change _ ≫ extend A (freeLeft A X) = _
  rw [extend, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    freeLeft_insert, id_whiskerRight, comp_id]

instance free_right_iso (X : C) :
    IsIso (leftLift A (freeBimod A X) (rightLift (freeBimod A X) (freeBimodUnit A X))) := by
  rw [free_right_ext]
  infer_instance

end

variable {A} (P : Modules A) {N : Modules A} (f : X ⟶ N.X)

/-- Multiply on the left and pass to the relative product. -/
def evaluate : A ⊗ (X ⊗ P.X) ⟶ (N ⊗ P).X :=
  (α_ A X P.X).inv ≫ front N (leftLift A N f) P

theorem evaluate_eq :
    evaluate P f = leftLift A (N ⊗ P) (front N f P) := by
  rw [evaluate, leftLift, front, front, leftLift, whiskerLeft_comp, assoc, left,
    associator_inv_naturality_middle_assoc, comp_whiskerRight, assoc]

instance evaluate_iso (X : C) : IsIso (evaluate P (freeBimodUnit A X)) := by
  rw [evaluate]
  infer_instance

@[reassoc] theorem evaluate_insert :
    insertLeft A (X ⊗ P.X) ≫ evaluate P f = f ▷ P.X ≫ q N P := by
  rw [evaluate_eq, leftLift_insert]
  rfl

@[reassoc] theorem evaluate_first {M : Modules A} (g : N ⟶ M) :
    evaluate P f ≫ (g ▷ P).hom = evaluate P (f ≫ g.hom) := by
  rw [evaluate, evaluate, front, front, assoc, assoc, q_first, ← comp_whiskerRight_assoc,
    leftLift_map]

@[reassoc] theorem evaluate_second {M : Modules A} (g : P ⟶ M) :
    evaluate P f ≫ (N ◁ g).hom = A ◁ X ◁ g.hom ≫ evaluate M f := by
  rw [evaluate, evaluate, front, front, assoc, assoc, q_second,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]

@[reassoc] theorem evaluate_pre {Y : C} (g : Y ⟶ X) :
    A ◁ g ▷ P.X ≫ evaluate P f = evaluate P (g ≫ f) := by
  rw [evaluate, evaluate, associator_inv_naturality_middle_assoc, front, front,
    ← comp_whiskerRight_assoc, leftLift, leftLift, whiskerLeft_comp, assoc (A ◁ g)]

end CatLib.BimoduleCenter
