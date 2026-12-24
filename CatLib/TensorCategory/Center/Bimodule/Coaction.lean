/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:14:25 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.TestAction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The coaction attached to a central bimodule

The half-braiding on the free bimodule on the tensor unit induces
`δ : P ⟶ A ⊗ P`. Its extension by the right action is invertible.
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
variable (P : Center (Modules A)) {X Y : C} {M N : Modules A}

/-- The descent coaction on the underlying left module. -/
def coaction : P.1.X ⟶ A ⊗ P.1.X :=
  (ρ_ P.1.X).inv ≫ test P (𝟙_ C) ≫ A ◁ (λ_ P.1.X).hom

@[reassoc] theorem test_unit :
    test P (𝟙_ C) ≫ A ◁ (λ_ P.1.X).hom = (ρ_ P.1.X).hom ≫ coaction P := by
  rw [coaction, Iso.hom_inv_id_assoc]

@[reassoc] theorem evaluate_unit (M : Modules A) :
    evaluate (N := 𝟙_ (Modules A)) M η[A] ≫ (λ_ M).hom.hom =
      A ◁ (λ_ M.X).hom ≫ M.actLeft := by
  have e : leftLift A (𝟙_ (Modules A)) η[A] = (ρ_ A).hom := MonObj.mul_one A
  rw [evaluate, front, assoc, assoc, q_left, e]
  monoidal

@[reassoc] theorem counit :
    coaction P ≫ P.1.actLeft = 𝟙 P.1.X := by
  rw [coaction, assoc, assoc, ← evaluate_unit, test_eval_assoc, swap_unit, q_right]
  have e : P.1.X ◁ η[A] ≫ P.1.actRight = (ρ_ P.1.X).hom := P.1.actRight_one
  rw [e, Iso.inv_hom_id]

@[reassoc] theorem coaction_left :
    P.1.actLeft ≫ coaction P = A ◁ coaction P ≫ freeLeft A P.1.X := by
  rw [coaction, rightUnitor_inv_naturality_assoc, test_left_assoc]
  unfold freeLeft
  monoidal

/-- The canonical map on the two outer algebra factors. -/
def canonical : P.1.X ⊗ A ⟶ A ⊗ P.1.X :=
  coaction P ▷ A ≫ (α_ A P.1.X A).hom ≫ A ◁ P.1.actRight

theorem canonical_eq :
    canonical P = (ρ_ P.1.X).inv ▷ A ≫ extended P (𝟙_ C) ≫ A ◁ (λ_ P.1.X).hom := by
  unfold canonical coaction extended
  monoidal

instance canonical_iso : IsIso (canonical P) := by
  rw [canonical_eq]
  infer_instance

end CatLib.BimoduleCenter
