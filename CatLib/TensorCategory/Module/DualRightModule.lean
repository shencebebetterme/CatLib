/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:27:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraTensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The dual of an internal right module (EGNO 7.8.6(i))

EGNO's right dual `*N` is Mathlib's left dual `ᘁN`. Transpose the right action
across evaluation to obtain the left action on this dual. The evaluation
pairing is then balanced by construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules

open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
    (N : RightModules A) [HasLeftDual N.A]

local notation "D" => (ᘁN.A : C)

/-- The transpose of the right action with respect to the duality pairing. -/
def dualActionMap : A ⊗ D ⟶ D :=
  tensorLeftHomEquiv (A ⊗ D) D N.A (𝟙_ C)
    ((α_ N.A A D).inv ≫ N.a ▷ D ≫ ε_ D N.A) ≫ (ρ_ D).hom

/-- Evaluation converts the dual action into the original right action. -/
@[reassoc] theorem dualActionMap_eval :
    N.A ◁ dualActionMap N ≫ ε_ D N.A = (α_ N.A A D).inv ≫ N.a ▷ D ≫ ε_ D N.A := by
  apply (tensorLeftHomEquiv (A ⊗ D) D N.A (𝟙_ C)).injective
  rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation]
  simp [dualActionMap]

private theorem dual_ext {T : C} {f g : T ⟶ D}
    (h : N.A ◁ f ≫ ε_ D N.A = N.A ◁ g ≫ ε_ D N.A) : f = g := by
  apply (cancel_mono (ρ_ D).inv).mp
  simpa only [tensorLeftHomEquiv_whiskerLeft_comp_evaluation] using
    congrArg (tensorLeftHomEquiv T D N.A (𝟙_ C)) h

/-- EGNO 7.8.6(i), with the target of the action corrected to the dual of `N`.
The instance is chosen explicitly, since the object `N.A` need not determine
its original right action. -/
@[instance_reducible] def dualAction : ModObj A D where
  smul := dualActionMap N
  one_smul := by
    change η[A] ▷ D ≫ dualActionMap N = (λ_ D).hom
    apply dual_ext N
    rw [whiskerLeft_comp, Category.assoc, dualActionMap_eval,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    have unit : N.A ◁ η[A] ≫ N.a = (ρ_ N.A).hom := N.action.unit
    rw [unit]
    monoidal
  mul_smul := by
    change μ[A] ▷ D ≫ dualActionMap N =
      (α_ A A D).hom ≫ A ◁ dualActionMap N ≫ dualActionMap N
    apply dual_ext N
    simp only [whiskerLeft_comp, Category.assoc, dualActionMap_eval]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, dualActionMap_eval]
    have assoc : N.A ◁ μ[A] ≫ N.a = (α_ N.A A A).inv ≫ N.a ▷ A ≫ N.a := N.action.assoc
    rw [assoc]
    monoidal

/-- The coequalizer relation for the evaluation map. -/
theorem balanced_evaluation :
    letI := dualAction N
    relativeTensor.Balanced N.action (ε_ D N.A) := by
  change N.a ▷ D ≫ ε_ D N.A = ((α_ N.A A D).hom ≫ N.A ◁ dualActionMap N) ≫ ε_ D N.A
  rw [Category.assoc, dualActionMap_eval, Iso.hom_inv_id_assoc]

/-- The dual of a right-linear map is left-linear for the transposed actions. -/
theorem dualActionMap_naturality {N' : RightModules A} [HasLeftDual N'.A] (f : N ⟶ N') :
    A ◁ leftAdjointMate f.f ≫ dualActionMap N =
      dualActionMap N' ≫ leftAdjointMate f.f := by
  apply dual_ext N
  simp only [whiskerLeft_comp, Category.assoc, dualActionMap_eval,
    leftAdjointMate_comp_evaluation]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc, dualActionMap_eval,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← hom_comm A f,
    comp_whiskerRight, Category.assoc]

end CatLib.RightModules
