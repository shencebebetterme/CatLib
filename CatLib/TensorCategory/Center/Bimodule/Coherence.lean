/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:27:32 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Generators
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Functoriality and associativity on a single set of generators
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

variable (P : Modules A) {X : C} (i : X ⟶ P.X)
variable {M N : Modules A}

@[reassoc] theorem front_map (f : M ⟶ N) :
    front P i M ≫ (P ◁ f).hom = X ◁ f.hom ≫ front P i N := by
  rw [front, assoc, q_second, ← whisker_exchange_assoc, front]

@[reassoc] theorem back_map (f : M ⟶ N) :
    back P i M ≫ (f ▷ P).hom = f.hom ▷ X ≫ back P i N := by
  rw [back, assoc, q_first, whisker_exchange_assoc, back]

variable (M N)

@[reassoc] theorem front_assoc :
    front P i M ▷ N.X ≫ q (P ⊗ M) N ≫ (α_ P M N).hom.hom =
      (α_ X M.X N.X).hom ≫ X ◁ q M N ≫ front P i (M ⊗ N) := by
  rw [front, comp_whiskerRight, assoc, q_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, front]

@[reassoc] theorem middle_assoc :
    back P i M ▷ N.X ≫ q (M ⊗ P) N ≫ (α_ M P N).hom.hom =
      (α_ M.X X N.X).hom ≫ M.X ◁ front P i N ≫ q M (P ⊗ N) := by
  rw [back, comp_whiskerRight, assoc, q_assoc, associator_naturality_middle_assoc,
    front, whiskerLeft_comp, assoc]

@[reassoc] theorem back_assoc :
    q M N ▷ X ≫ back P i (M ⊗ N) ≫ (α_ M N P).hom.hom =
      (α_ M.X N.X X).hom ≫ M.X ◁ back P i N ≫ q M (N ⊗ P) := by
  rw [back, assoc, ← whisker_exchange_assoc, q_assoc, associator_naturality_right_assoc,
    back, whiskerLeft_comp, assoc]

end CatLib.BimoduleCenter
