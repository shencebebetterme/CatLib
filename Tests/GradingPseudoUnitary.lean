/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:28:30 +08:00
-/
module

import CatLib.FusionCategory.Grading.PseudoUnitary

/-! # Neutral components and the actual subgroup of degrees -/

noncomputable section
open CategoryTheory CatLib CatLib.TensorCategory
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

example (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ] (ff : F.FullyFaithful)
    (index : fusionGlobalFPDim (C := C) ℂ = 2 * fusionGlobalFPDim (C := D) ℂ)
    (p : IsPseudoUnitary D) : IsPseudoUnitary C :=
  (FusionImage.pseudoUnitary_iff_of_index_two F ff index).mpr p

variable [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading ℂ C G)

example : Finite γ.support := inferInstance

example (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ (globalDim ℂ C) = globalDim ℂ C ↔
      σ (globalDim ℂ (γ.Component 1)) = globalDim ℂ (γ.Component 1) := by
  rw [γ.globalDim_eq_card_support_mul, map_mul, map_natCast]
  exact mul_right_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

example (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ] (ff : F.FullyFaithful)
    (image : ∀ X : C, F.essImage X ↔ γ.component ℂ C 1 X) :
    HasPseudoUnitaryConjugate C ↔ HasPseudoUnitaryConjugate D :=
  γ.hasPseudoUnitaryConjugate_iff_neutral.trans
    (γ.tensorEquivalent_neutral F ff image).hasPseudoUnitaryConjugate_iff.symm

#print axioms FusionGrading.onSupport_faithful
#print axioms FusionGrading.globalFPDim_eq_card_support_mul
#print axioms FusionGrading.globalDim_eq_card_support_mul
#print axioms FusionGrading.pseudoUnitary_iff_neutral
#print axioms FusionGrading.hasPseudoUnitaryConjugate_iff_neutral
#print axioms FusionImage.pseudoUnitary_iff_of_index_two
