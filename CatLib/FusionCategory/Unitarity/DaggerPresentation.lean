/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:25:00 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Linear.Comparison
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence

/-! # From algebraic daggers to Hilbert models

The positive dagger of a unitary fusion datum determines the norms of the
finite-dimensional morphism spaces. A proper braided dagger can first be
corrected by signs. Both constructions give a tensor equivalence from a
category of graded Hilbert spaces.
-/

@[expose] public section
namespace CatLib
open CategoryTheory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- No choice of norms or of duals is required as input. -/
theorem TensorCategory.IsUnitaryFusion.unitaryModel (D : Type*) [Category* D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [AdmitsFusion ℂ D]
    [DaggerCategory D] [DaggerLinear D] [TensorCategory.IsUnitaryFusion D] :
    Nonempty (UnitaryModel D) := by
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := D)).some
  let := AdmitsFusion.withDuals ℂ D
  let := TensorCategory.IsUnitaryFusion.admitsCStarNorm D
  let := AdmitsCStarNorm.toCStarCategory D
  let := UnitaryFusionCategory.ofExisting D
  exact ⟨UnitaryModel.ofUnitary D⟩

/-- A proper braided monoidal dagger yields a unitary fusion model after
sign correction and a compatible choice of norms. -/
theorem FusionCategory.IsUnitary.unitaryModel {P : Type*} [Category* P]
    [FusionCategory ℂ P] [BraidedCategory P]
    (h : FusionCategory.IsUnitary P) : Nonempty (UnitaryModel P) := by
  obtain ⟨U⟩ := h
  let := AdmitsFusion.ofExisting ℂ P
  obtain ⟨d, dl, m⟩ := TensorCategory.UnitaryStructure.exists_isUnitaryBraidedFusion U
  exact TensorCategory.IsUnitaryFusion.unitaryModel P

end CatLib
