/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:16:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalRightModules
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The right module dual to a left module (EGNO 7.8.6(i) and (7.58))

The action on the dual is the transpose of the original action.
We use the evaluation identity to characterize the transpose, so no
pivotal structure or identification of opposite duals is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (A M : C) [MonObj A]
  [ModObj A M] [HasRightDual M]
local notation "D" => (Mᘁ : C)
local notation "p" => ModObj.smul (M := A) (X := M)

/-- The right action on the dual of a left module. -/
def rightDualAction : D ⊗ A ⟶ D :=
  tensorRightHomEquiv (D ⊗ A) M D (𝟙_ C)
    ((α_ D A M).hom ≫ D ◁ p ≫ ε_ M D) ≫ (λ_ D).hom

/-- Evaluation is balanced for the transpose of the action. -/
@[reassoc] theorem rightDualAction_eval :
    rightDualAction A M ▷ M ≫ ε_ M D = (α_ D A M).hom ≫ D ◁ p ≫ ε_ M D := by
  apply (tensorRightHomEquiv (D ⊗ A) M D (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [rightDualAction]

private theorem dual_ext {T : C} {f g : T ⟶ D}
    (h : f ▷ M ≫ ε_ M D = g ▷ M ≫ ε_ M D) : f = g := by
  apply (cancel_mono (λ_ D).inv).mp
  simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using
    congrArg (tensorRightHomEquiv T M D (𝟙_ C)) h

/-- EGNO (7.58). The `A`-module structure on the dual of a left module. -/
def dualOfLeft : RightModules A :=
  ofAction (X := D) {
    act := rightDualAction A M
    unit := by
      apply dual_ext
      rw [comp_whiskerRight, Category.assoc, rightDualAction_eval,
        associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ModObj.one_smul_self]
      monoidal
    assoc := by
      apply dual_ext
      simp only [comp_whiskerRight, Category.assoc, rightDualAction_eval]
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ModObj.mul_smul_self,
        associator_naturality_left_assoc, ← whisker_exchange_assoc, rightDualAction_eval]
      simp only [whiskerLeft_comp, Category.assoc]
      monoidal }

/-- The right module dual to the left regular module, as in EGNO (7.66). -/
def dualRegular (A : C) [MonObj A] [HasRightDual A] : RightModules A :=
  letI := ModObj.regular A
  dualOfLeft A A

end CatLib.RightModules
