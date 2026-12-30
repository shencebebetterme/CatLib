/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:50:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.PointedCondensation
public import CatLib.FusionCategory.Pointed.AlgebraSubobjects

/-! # The pointed subalgebras of the canonical algebra

For a fusion center, the canonical algebra's pointed subalgebras
are the subgroups of the central lifts of the tensor unit. This also
describes them by characters of the universal grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

attribute [local instance] centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [FusionCategory k C] [IsFusionCategory k (Center C)]
attribute [local instance] fusionOfCenter centerCondensableAction

/-- Actual pointed connected étale subalgebras inside the canonical
algebra, ordered by inclusion over the fixed algebra. -/
def canonicalPointedSubobjects :
    pointedEtaleSubalgebras k (canonicalAlgebra k C).X ≃o Subgroup (forgetUnits C).ker :=
  (canonicalAlgebra_lagrangian_of_isFusion k C).1.pointedSubobjectIntervalOfEq
    (pointedPart_canonical_support k C)

theorem canonicalPointedSubobjects_map
    (P : pointedEtaleSubalgebras k (canonicalAlgebra k C).X) :
    (canonicalPointedSubobjects k C P).map (forgetUnits C).ker.subtype =
      P.property.1.invertibleSupport :=
  (canonicalAlgebra_lagrangian_of_isFusion k C).1.pointedSubobjectIntervalOfEq_map
    (pointedPart_canonical_support k C) P

theorem canonicalPointedSubobjects_fpDim
    (P : pointedEtaleSubalgebras k (canonicalAlgebra k C).X) :
    fusionFPDim k (P.val : Mon (Center C)).X = Nat.card (canonicalPointedSubobjects k C P) :=
  (canonicalAlgebra_lagrangian_of_isFusion k C).1.fpDim_pointedSubobjectIntervalOfEq
    (pointedPart_canonical_support k C) P

/-- The same lattice written using grading characters of C. -/
def canonicalCharacterSubobjects :
    pointedEtaleSubalgebras k (canonicalAlgebra k C).X ≃o
      Subgroup (semisimpleUniversalGradingGroup k C →* kˣ) :=
  (canonicalPointedSubobjects k C).trans (characterKernel k C).mapSubgroup

end CatLib.FusionCenter
