/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.Pivotal

@[expose] public section
/-! # Naturality of the monoidal structure of the double dual -/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

/-- The left trace of the comparison of the unit with its double dual is one. -/
theorem leftQuantumTrace_unitDoubleDualIso :
    leftQuantumTrace (unitDoubleDualIso (C := C)).inv = 𝟙 (𝟙_ C) := by
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (unitRightDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
      hasRightDualUnit (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  rw [leftQuantumTrace]
  simp only [unitDoubleDualIso, rightDualMapIso, Iso.trans_inv, Iso.symm_inv, comp_whiskerRight,
    Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, reassoc_of% hη, evaluation_unit, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The right trace of the comparison of the unit with its double dual is one. -/
theorem rightQuantumTrace_unitDoubleDualIso :
    rightQuantumTrace (unitDoubleDualIso (C := C)).hom = 𝟙 (𝟙_ C) := by
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (unitRightDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
      hasRightDualUnit (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  rw [rightQuantumTrace]
  simp only [unitDoubleDualIso, rightDualMapIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange_assoc, reassoc_of% hη,
    evaluation_unit, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

end Canon
