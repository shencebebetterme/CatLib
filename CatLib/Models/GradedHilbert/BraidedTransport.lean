/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:42:18 +08:00
-/
module

public import CatLib.Models.GradedHilbert.UnitaryFusion
public import CatLib.CategoryTheory.Linear.BraidedGenerators
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.TensorCategory.Unitary.Modular

/-! # A unitary braiding on the Hilbert presentation

The tensor equivalence of any graded Hilbert model pulls back the
specified braiding. Automatic unitarity applies even in the presence
of transparent objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedHilbert.UnitaryModel
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

variable {C : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C] [BraidedCategory C]
  (V : UnitaryModel C)

/-- The braiding uses the very same tensorators as the Hilbert presentation. -/
@[instance_reducible] def braiding : BraidedCategory V.Category :=
  BraidedCategory.ofFullyFaithful V.tensorEquivalence.functor

@[instance_reducible] def braided :
    letI := V.braiding
    V.tensorEquivalence.functor.Braided :=
  TensorGenerators.pullBraided V.tensorEquivalence.functor

/-- The graded Hilbert source now has unitary crossings. -/
@[instance_reducible] def braidedFusion : UnitaryBraidedFusionCategory V.Category := by
  let := V.braiding
  exact { (inferInstance : UnitaryFusionCategory V.Category) with
    braided := V.braiding
    braiding_unitary := Unitary.automatic_braiding }

attribute [local instance] braiding braided

/-- The original tensor equivalence, now preserving the braiding. -/
def braidedComparison : LinearBraidedEquivalence ℂ V.Category C where
  equiv := V.tensorEquivalence
  additive := inferInstanceAs V.tensorEquivalence.functor.Additive
  linear := inferInstanceAs (V.tensorEquivalence.functor.Linear ℂ)
  braided := V.braided

end CatLib.GradedHilbert.UnitaryModel
