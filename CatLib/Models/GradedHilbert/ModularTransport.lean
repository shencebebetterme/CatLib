/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:36:57 +08:00
-/
module

public import CatLib.Models.GradedHilbert.BraidedTransport
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.Modular.DataEquiv

/-! # Transport of modular structure to a unitary presentation

A Hilbert presentation supplies a fixed linear tensor equivalence.
Pulling back the braiding and the ribbon along that same equivalence
preserves both matrices on the induced labels. A positive modular
ribbon thus gives a unitary modular structure for the given dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedHilbert.UnitaryModel
open CategoryTheory FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

variable {C : Type*} [CategoryTheory.Category C] [BraidedFusionCategory ℂ C]
  (V : UnitaryModel C)

attribute [local instance] braiding braidedFusion

variable (r : RibbonStructure C)

/-- Pull back the specified twist, including its duality equation. -/
def pulledRibbon : RibbonStructure V.Category := r.pullback V.braidedComparison.equiv.functor

theorem preserves_twist :
    PreservesTwist V.braidedComparison.equiv.functor (V.pulledRibbon r).θ r.θ :=
  r.map_pullback V.braidedComparison.equiv.functor

/-- The labels are those of the original tensor equivalence. -/
def modularComparison : ModularDataEquiv ℂ (V.pulledRibbon r) r :=
  ModularDataEquiv.ofPreservesTwist ℂ _ _ V.braidedComparison (V.preserves_twist r)

theorem modularComparison_labels :
    (V.modularComparison r).labels = SimpleClass.equivOfEquivalence V.tensorEquivalence := rfl

/-- Pullback of a positive ribbon is unitary with no nondegeneracy assumption. -/
theorem unitaryOfPositive (p : PositiveRibbon r) : IsUnitaryRibbon (V.pulledRibbon r) :=
  (isUnitaryRibbon_iff_positive _).mpr ((V.modularComparison r).symm.toSMatrixEquiv.positive p)

/-- The ribbon on a positive modular target gives a unitary modular
structure on the graded Hilbert source, with its original dagger. -/
@[instance_reducible] def modularOfPositive (p : PositiveRibbon r) (m : r.IsModular ℂ) :
    UMTC V.Category := by
  have mod := (V.modularComparison r).toSMatrixEquiv.modular_iff.mpr m
  have unit := V.unitaryOfPositive r p
  let := PremodularCategory.ofRibbon ℂ (V.pulledRibbon r)
  let := ModularFusionCategory.ofModular ℂ mod
  exact UnitaryModularTensorCategory.ofExisting V.Category unit

end CatLib.GradedHilbert.UnitaryModel
