/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:12:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Test
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Evaluation across a product of two bimodules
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

variable (P : Modules A) {X Y : C} {M N : Modules A}

def pair (f : X ⟶ M.X) (g : Y ⟶ N.X) : X ⊗ Y ⟶ (M ⊗ N).X :=
  (f ⊗ₘ g) ≫ q M N

variable (f : X ⟶ M.X) (g : Y ⟶ N.X)

@[reassoc] theorem front_pair :
    front (M ⊗ N) (pair f g) P ≫ (α_ M N P).hom.hom =
      (α_ X Y P.X).hom ≫ X ◁ front N g P ≫ front M f (N ⊗ P) := by
  simp only [front, pair, comp_whiskerRight, assoc]
  rw [q_assoc, tensorHom_def', comp_whiskerRight, assoc, associator_naturality_left_assoc,
    associator_naturality_middle_assoc, ← whisker_exchange_assoc, whiskerLeft_comp, assoc]

@[reassoc] theorem evaluate_pair :
    evaluate P (pair f g) ≫ (α_ M N P).hom.hom =
      A ◁ (α_ X Y P.X).hom ≫ A ◁ X ◁ front N g P ≫ evaluate (N ⊗ P) f := by
  rw [evaluate_eq, leftLift_map, front_pair, evaluate_eq]
  simp only [leftLift, whiskerLeft_comp, assoc]

@[reassoc] theorem front_middle :
    front M f P ▷ Y ≫ (M ⊗ P).X ◁ g ≫ q (M ⊗ P) N ≫ (α_ M P N).hom.hom =
      (α_ X P.X Y).hom ≫ X ◁ (P.X ◁ g ≫ q P N) ≫ front M f (P ⊗ N) := by
  rw [front, comp_whiskerRight, assoc, ← whisker_exchange_assoc, q_assoc,
    associator_naturality_right_assoc, associator_naturality_left_assoc]
  rw [front, ← whisker_exchange_assoc, ← whisker_exchange_assoc, whiskerLeft_comp, assoc]

@[reassoc] theorem evaluate_middle :
    evaluate P f ▷ Y ≫ (M ⊗ P).X ◁ g ≫ q (M ⊗ P) N ≫ (α_ M P N).hom.hom =
      (α_ A (X ⊗ P.X) Y).hom ≫ A ◁ (α_ X P.X Y).hom ≫
        A ◁ X ◁ (P.X ◁ g ≫ q P N) ≫ evaluate (P ⊗ N) f := by
  rw [evaluate, comp_whiskerRight, assoc, front_middle, evaluate]
  monoidal

@[reassoc] theorem evaluate_right :
    evaluate P f ▷ A ≫ (M ⊗ P).actRight =
      (α_ A (X ⊗ P.X) A).hom ≫ A ◁ (α_ X P.X A).hom ≫
      A ◁ X ◁ P.actRight ≫ evaluate P f := by
  rw [evaluate, comp_whiskerRight, assoc, front_right]
  monoidal

@[reassoc] theorem evaluate_left :
    A ◁ evaluate P f ≫ (M ⊗ P).actLeft =
      freeLeft A (X ⊗ P.X) ≫ evaluate P f := by
  rw [evaluate_eq]
  exact (leftLift_linear A _).symm

end CatLib.BimoduleCenter
