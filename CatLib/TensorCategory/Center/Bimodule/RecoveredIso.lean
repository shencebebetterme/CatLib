/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:19:42 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Recovered
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The reconstructed crossing is natural and invertible

Under the two free-module identifications the extended test is the
reconstructed crossing tensored by the algebra on the left and right.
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

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]
variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]
variable (P : Center (Modules A))

@[reassoc] theorem recovered_natural {X Y : C} (f : X ⟶ Y) :
    fixed P ◁ f ≫ recovered P Y = recovered P X ≫ f ▷ fixed P := by
  apply (cancel_mono (Y ◁ inclusion P)).mp
  apply (cancel_mono (insertLeft A (Y ⊗ P.1.X))).mp
  simp only [assoc]
  rw [← recovered_test, ← whisker_exchange_assoc f (inclusion P),
    ← insertLeft_natural A (f ▷ P.1.X), ← recovered_test_assoc,
    ← test_natural, whisker_exchange_assoc]

@[reassoc] theorem test_extension (X : C) :
    leftLift A P.1 (inclusion P) ▷ X ≫ test P X =
      (α_ A (fixed P) X).hom ≫ A ◁ recovered P X ≫ A ◁ X ◁ inclusion P := by
  rw [leftLift, comp_whiskerRight, assoc, test_left, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, recovered_test, whiskerLeft_comp, whiskerLeft_comp,
    assoc, assoc, freeLeft_insert, comp_id]

theorem extended_factor (X : C) :
    leftLift A P.1 (inclusion P) ▷ X ▷ A ≫ extended P X =
      (α_ A (fixed P) X).hom ▷ A ≫ (A ◁ recovered P X) ▷ A ≫
      (α_ A (X ⊗ fixed P) A).hom ≫ A ◁ (α_ X (fixed P) A).hom ≫
      A ◁ X ◁ rightLift P.1 (inclusion P) := by
  rw [extended, ← comp_whiskerRight_assoc, test_extension, rightLift]
  monoidal

instance recovered_isIso (X : C) : IsIso (recovered P X) := by
  have h := extended_factor P X
  rw [← IsIso.inv_comp_eq] at h
  have j : IsIso ((A ◁ recovered P X) ▷ A) := by
    have e : IsIso ((A ◁ recovered P X) ▷ A ≫
        (α_ A (X ⊗ fixed P) A).hom ≫ A ◁ (α_ X (fixed P) A).hom ≫
        A ◁ X ◁ rightLift P.1 (inclusion P)) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((α_ A (X ⊗ fixed P) A).hom ≫
      A ◁ (α_ X (fixed P) A).hom ≫ A ◁ X ◁ rightLift P.1 (inclusion P))
  have : IsIso ((tensorRight A).map (A ◁ recovered P X)) := j
  have : IsIso ((tensorLeft A).map (recovered P X)) :=
    isIso_of_reflects_iso (A ◁ recovered P X) (tensorRight A)
  exact isIso_of_reflects_iso _ (tensorLeft A)

end CatLib.BimoduleCenter
