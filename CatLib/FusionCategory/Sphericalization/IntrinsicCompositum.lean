/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:32:14 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.IntrinsicField
public import CatLib.FusionCategory.Sphericalization.LiftFieldMembership

/-! # The intrinsic and Frobenius–Perron dimensions share a bounded-degree field -/
@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory FusionCenter IntermediateField
open scoped IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The positive-character projector in the spherical cover places the
Frobenius–Perron global dimension in the signed dimension field. -/
theorem globalFPDim_mem_dimensionField :
    (fusionGlobalFPDim (C:=C) ℂ:ℂ) ∈ dimensionField C := by
  apply globalFPDim_mem_liftDimensionField C (dimensionField C).toSubfield
  intro i
  exact subset_adjoin ℚ (Set.range (simpleDimension C)) ⟨i,rfl⟩

/-- Both global dimensions together generate a field of degree at most the
rank, even when individual simple objects are exchanged by duality. -/
theorem globalDimensions_degree_le_rank
    (s : ∀ i : SimpleClass C,i.rep ≅ (doubleDual C).obj i.rep) :
    Module.finrank ℚ (ℚ⟮categoricalDimOfIso ℂ s⟯ ⊔ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯ :
      IntermediateField ℚ ℂ) ≤
      Fintype.card (SimpleClass C) := by
  let : FiniteDimensional ℚ (dimensionField C) := dimensionField_finite C
  apply (finrank_le_of_le_right (E:=dimensionField C) _).trans (dimensionField_degree_le_rank C)
  exact sup_le (intrinsicField_le s) (adjoin_simple_le_iff.mpr globalFPDim_mem_dimensionField)

end CatLib.IntrinsicSphericalization
