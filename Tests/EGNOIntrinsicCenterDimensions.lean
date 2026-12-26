/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:02:58 +08:00
-/
import CatLib.FusionCategory.Dimension.MoritaCategorical

open CatLib CatLib.FusionCenter CategoryTheory
#print axioms squaredNorm_pivotal
#print axioms pivotal_center_dimension_square
#print axioms braided_center_dimension_square
#print axioms categoricalDimOfIso_equivalence
#print axioms AreCategoricallyMoritaEquivalent.center_categoricalDim
#print axioms AreCategoricallyMoritaEquivalent.categoricalDim_of_pivotal
#print axioms AreCategoricallyMoritaEquivalent.categoricalDim_of_braided

attribute [local instance] centerRigid
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]

example [IsFusionCategory k (Center C)] :
    letI := FusionCategory.ofExisting k (Center C)
    FusionCategory.intrinsicDim k (Center C) = FusionCategory.intrinsicDim k C ^ 2 :=
  FusionCategory.intrinsicDim_center_of_isFusion k C

example (h : FusionCategory.intrinsicDim k C ≠ 0) :
    letI := fusionCategory_center_of_intrinsicDim_ne_zero k C h
    letI := FusionCategory.ofExisting k (Center C)
    FusionCategory.intrinsicDim k (Center C) ≠ 0 := by
  let := fusionCategory_center_of_intrinsicDim_ne_zero k C h
  let := FusionCategory.ofExisting k (Center C)
  rw [FusionCategory.intrinsicDim_center_of_ne_zero k C h]
  exact pow_ne_zero _ h

example [CharZero k] {D : Type*} [Category* D] [FusionCategory k D]
    (e : AreCategoricallyMoritaEquivalent k C D) :
    FusionCategory.intrinsicDim k C = FusionCategory.intrinsicDim k D :=
  e.intrinsicDim

#print axioms FusionCategory.intrinsicDim_center_of_isFusion
#print axioms AreCategoricallyMoritaEquivalent.intrinsicDim
