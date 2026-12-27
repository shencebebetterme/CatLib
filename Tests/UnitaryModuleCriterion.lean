/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:39:26 +08:00
-/
import CatLib.FusionCategory.Unitarity.ModuleCriterion

/-! # The unit action on a unitary module category -/

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib CatLib.TensorCategory

variable (C M : Type*) [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C]
    [IsUnitaryFusion C] [Category* M] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [DaggerLinear M] [MonoidalLeftAction C M]

-- The analytic criterion does not need an extra equivalence hypothesis.
-- Recover a linear dagger inverse and unitary comparisons in both directions.
example [IsUnitaryModuleCategory C M] :
    let F := actionLeft M (𝟙_ C)
    F.Additive ∧ F.Linear ℂ ∧ Unitary.PreservesDagger F ∧
    ∃ G : M ⥤ M, G.Additive ∧ G.Linear ℂ ∧ Unitary.PreservesDagger G ∧
      (∃ i : F ⋙ G ≅ 𝟭 M, ∀ m, IsUnitaryIso (i.app m)) ∧
      (∃ i : G ⋙ F ≅ 𝟭 M, ∀ m, IsUnitaryIso (i.app m)) := by
  obtain ⟨ha, hl, hd, e, he⟩ := IsUnitaryModuleCategory.unit_action (C := C) (M := M)
  exact ⟨ha, hl, hd, 𝟭 M, inferInstance, inferInstance, fun _ => rfl, ⟨e, he⟩, ⟨e, he⟩⟩

#print axioms Unitary.Modules.DaggerAction.of_assoc
#print axioms IsSemisimpleCStarCategory.finite_iff
#print axioms isUnitaryModuleCategory_iff
#print axioms IsUnitaryModuleCategory.unit_action
