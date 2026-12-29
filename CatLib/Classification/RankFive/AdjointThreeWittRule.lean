/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:53 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointThreeWitt
public import CatLib.FusionCategory.Witt.PrimitiveForms

/-! # Primitive twist coordinates for the adjoint rule of SU(3) at level four -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour.WittFamily
open CategoryTheory Witt FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The twist at label three is the primitive seventh root itself. -/
theorem primitiveRule : PrimitiveRule family rule 3 1 where
  coprime := by decide
  realizes z := relabels_iff_exists_categoryTable.mpr ⟨_,table z⟩
  nondegenerate _ _ _ _ h := nondegenerate h
  ribbons _ _ _ _ h := unique_ribbon h
  property X h := by
    obtain ⟨e,w⟩ := h.exists_categoryTable
    exact propertyS w
  measure _ _ h r := ⟨_,class_eq h r,(pow_one _).symm⟩

end CatLib.AdjointThreeFour.WittFamily
