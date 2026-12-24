/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:18:03 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.FixedProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The recovered half-braiding on the coinvariants

The two unit specializations of the free product law put the value
of the crossing in successive equalizers. The resulting map is
characterized by a single formula on generators.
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

variable (P : Center (Modules A)) (X : C)

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] in
@[reassoc] theorem insert_tensor (U : C) :
    insertLeft A U ▷ X ≫ (α_ A U X).hom = insertLeft A (U ⊗ X) := by
  unfold insertLeft
  monoidal

variable [HasEqualizers C]

theorem equalizes_first :
    (inclusion P ▷ X ≫ test P X) ≫ A ◁ insertLeft A (X ⊗ P.1.X) =
      (inclusion P ▷ X ≫ test P X) ≫ insertLeft A (A ⊗ (X ⊗ P.1.X)) := by
  rw [assoc, ← coaction_test, ← comp_whiskerRight_assoc, invariant, comp_whiskerRight,
    assoc, insert_tensor_assoc, insertLeft_natural, assoc]

variable [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

def restricted : fixed P ⊗ X ⟶ X ⊗ P.1.X :=
  Fork.IsLimit.lift (unitEqualizer A _) _ (equalizes_first P X)

@[reassoc] theorem restricted_eq :
    restricted P X ≫ insertLeft A (X ⊗ P.1.X) = inclusion P ▷ X ≫ test P X :=
  (Fork.IsLimit.lift' (unitEqualizer A _) _ (equalizes_first P X)).2

theorem equalizes_second :
    restricted P X ≫ X ◁ insertLeft A P.1.X =
      restricted P X ≫ X ◁ coaction P := by
  apply (cancel_mono (insertLeft A (X ⊗ (A ⊗ P.1.X)))).mp
  rw [assoc, assoc, ← insertLeft_natural, ← insertLeft_natural,
    restricted_eq_assoc, restricted_eq_assoc, test_coaction]

variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]

/-- The half-braiding at `X`, extracted from an arbitrary central bimodule. -/
def recovered : fixed P ⊗ X ⟶ X ⊗ fixed P :=
  Fork.IsLimit.lift (fixedEqualizer P X) _ (equalizes_second P X)

@[reassoc] theorem recovered_eq :
    recovered P X ≫ X ◁ inclusion P = restricted P X :=
  (Fork.IsLimit.lift' (fixedEqualizer P X) _ (equalizes_second P X)).2

/-- The original free test, restricted to the fixed object. -/
@[reassoc] theorem recovered_test :
    inclusion P ▷ X ≫ test P X =
      recovered P X ≫ X ◁ inclusion P ≫ insertLeft A (X ⊗ P.1.X) := by
  rw [recovered_eq_assoc, restricted_eq]

/-- On every bimodule the ordinary crossing of the coinvariants gives
the original half-braiding on generators. -/
@[reassoc] theorem recovered_swap (N : Modules A) :
    front P.1 (inclusion P) N ≫ swap P N =
      recovered P N.X ≫ back P.1 (inclusion P) N := by
  have h := test_eval P (N := N) (𝟙 N.X)
  rw [whiskerLeft_id, id_comp] at h
  rw [front, assoc, ← h, recovered_test_assoc, evaluate_insert, id_whiskerRight, id_comp]
  rfl

end CatLib.BimoduleCenter
