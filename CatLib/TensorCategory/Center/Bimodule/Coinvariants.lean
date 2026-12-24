/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:15:53 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Coassociativity
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Coinvariants recover a central bimodule as a free left module

Tensoring by the algebra on the left need only preserve the coinvariant
equalizer for this part of the descent argument.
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

variable (P : Center (Modules A))

local notation "ηₗ" => insertLeft A
variable [HasEqualizers C]

/-- The subobject of elements with coaction `x ↦ 1 ⊗ x`. -/
abbrev fixed := equalizer (coaction P) (ηₗ P.1.X)

abbrev inclusion : fixed P ⟶ P.1.X := equalizer.ι (coaction P) (ηₗ P.1.X)

@[reassoc] theorem invariant :
    inclusion P ≫ coaction P = inclusion P ≫ ηₗ P.1.X := equalizer.condition _ _

omit [HasEqualizers C] in
@[reassoc] theorem left_coinvariant {X : C} (i : X ⟶ P.1.X)
    (h : i ≫ coaction P = i ≫ ηₗ P.1.X) :
    leftLift A P.1 i ≫ coaction P = A ◁ i := by
  rw [leftLift, assoc, coaction_left, ← whiskerLeft_comp_assoc, h,
    whiskerLeft_comp, assoc, freeLeft_insert, comp_id]

@[reassoc] theorem left_fixed :
    leftLift A P.1 (inclusion P) ≫ coaction P = A ◁ inclusion P :=
  left_coinvariant P _ (invariant P)

instance fixed_left [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)] :
    IsIso (leftLift A P.1 (inclusion P)) := by
  let h := isLimitOfHasEqualizerOfPreservesLimit (tensorLeft A) (coaction P) (ηₗ P.1.X)
  obtain ⟨k, e⟩ := Fork.IsLimit.lift' h (coaction P) (coassociativity P)
  change k ≫ A ◁ inclusion P = _ at e
  refine ⟨k, Fork.IsLimit.hom_ext h ?_, ?_⟩
  · change (_ ≫ k) ≫ A ◁ inclusion P = 𝟙 _ ≫ A ◁ inclusion P
    rw [assoc, e, left_fixed, id_comp]
  · rw [leftLift, ← assoc, e, counit]

/-- The canonical map compares the left and right extensions of the
same inclusion of coinvariants. -/
theorem compare_extensions :
    leftLift A P.1 (inclusion P) ▷ A ≫ canonical P =
      (α_ A (fixed P) A).hom ≫ A ◁ rightLift P.1 (inclusion P) := by
  rw [canonical, ← comp_whiskerRight_assoc, left_fixed,
    associator_naturality_middle_assoc, rightLift, whiskerLeft_comp]

/-- Conservativity of left tensoring suffices for right freeness. -/
instance fixed_right [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms] : IsIso (rightLift P.1 (inclusion P)) := by
  have : IsIso ((tensorLeft A).map (rightLift P.1 (inclusion P))) := by
    change IsIso (A ◁ rightLift P.1 (inclusion P))
    have h := compare_extensions P
    rw [← Iso.inv_comp_eq] at h
    rw [← h]
    infer_instance
  exact isIso_of_reflects_iso _ (tensorLeft A)

end CatLib.BimoduleCenter
