/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:55:36 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Equivariantization
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization
public import CatLib.Models.IzumiXu.Equivariantization
public import CatLib.Models.IzumiXu.Unitary
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # A unitary model for the rank-five Izumi equivariantization

Apply finite equivariantization to the Hilbert realization of the
multiplicity-six solution. The tensor equivalence identifies all five
labels with the fixed and induced objects in the reflection model.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Reflection
open CategoryTheory FusionTable
open CatLib.CyclicTwo (Two)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- A unitary presentation of the given reflection equivariantization. -/
def unitaryModel : GradedHilbert.UnitaryModel Fixed :=
  (IzumiXu.unitaryModel .six).equivariantization Two

/-- The realization also retains the forgetful functor to the Hilbert
model of the multiplicity-six category, up to monoidal comparison. -/
theorem unitary_forget : (IzumiXu.unitaryModel .six).RealizesForget Two unitaryModel :=
  (IzumiXu.unitaryModel .six).equivariantization_forget Two

/-- The marked unitary category that realizes the extremal fusion table. -/
def unitaryRealization : UnitaryRealization.{1,0} (RankFive.table_laws .izumiEquivariantization) :=
  .ofTableEquivalence _ numbering catalog unitaryModel.tensorEquivalence

theorem unitary_labels (i : Fin 5) :
    SimpleClass.equivOfEquivalence unitaryModel.tensorEquivalence
      (unitaryRealization.labels i) = numbering i :=
  UnitaryRealization.ofTableEquivalence_labels (RankFive.table_laws .izumiEquivariantization)
    numbering catalog unitaryModel.tensorEquivalence i

theorem unitary_fpDim (i : Fin 5) :
    fusionFPDim ℂ (unitaryRealization.labels i).rep = RankFive.extremalDimension i := by
  rw [← fpDim i,← categoryTable_fpDim ℂ numbering,← categoryTable_fpDim ℂ unitaryRealization.labels,
    unitaryRealization.table_eq,catalog]

/-- The maximal global dimension in the catalogue is attained by a
unitary fusion category. -/
theorem unitary_global_dimension :
    fusionGlobalFPDim (C := unitaryRealization.C) ℂ = 48 + 24 * Real.sqrt 3 :=
  (fusionGlobalFPDim_equivalence ℂ unitaryModel.tensorEquivalence).trans global_dimension

end CatLib.IzumiXu.Reflection
