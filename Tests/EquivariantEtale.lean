/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:08:06 +08:00
-/
module

import CatLib.FusionCategory.AnisotropicQuotient
import CatLib.TensorCategory.Equivariantization.MaximalCoset

/-! # Connected étale descent and restriction of equivariance -/

noncomputable section
open CatLib CategoryTheory CategoricalGroupAction CatLib.EquivariantObject
open scoped CatLib.EquivariantObject.SubgroupAction CatLib.FiniteGroupRepresentations Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

#print axioms IsSeparableAlgebraObject.of_map
#print axioms IsEtaleAlgebraObject.map
#print axioms IsConnectedEtaleAlgebraObject.of_map
#print axioms CondensableAlgebraClass.mapEmbedding_range_iff
#print axioms CondensableAlgebraClass.mapFunctor_isEquivalence_iff
#print axioms TensorExactSequence.etale_lift
#print axioms IsDominant.completelyAnisotropic_iff
#print axioms TensorExactSequence.etale_equivalence_iff
#print axioms EquivariantObject.condensation_is_restriction
#print axioms EquivariantObject.freeRegularCosetCondensation
#print axioms EquivariantObject.etale_equivalence_iff
#print axioms EquivariantObject.completelyAnisotropic_iff

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [CategoricalGroupAction G C]
  [TensorGroupAction k G C] [IsBraidedGroupAction G C]

-- The acting group need not be finite and the algebra need not be connected.
example (h : IsCompletelyAnisotropic k C) {A : EquivariantObject G C} [MonObj A]
    (a : IsEtaleAlgebraObject A) (X : EquivariantObject G C) : Centralizes X A :=
  etale_transparent h a X

variable [Fintype G] [NeZero (Fintype.card G : k)] (H : Subgroup G)

example : LinearBraidedEquivalence k (LocalModules (cosetAlgebra k H C).X)
    (EquivariantObject H C) := cosetCondensation k H C

example : (freeLocalCosetCondensation k H C).hom.IsMonoidal := inferInstance

example :
    letI := RightModules.braidedOfTransparent (cosetAlgebra k H C).X (cosetAlgebra_transparent k H C)
    (freeCosetCondensation k H C).hom.IsMonoidal :=
  freeCosetCondensation_monoidal k H C

-- These coincide even in positive characteristic prime to the group order.
example : IsMax (cosetClass k (⊥ : Subgroup G) C) ↔ IsTop (cosetClass k (⊥ : Subgroup G) C) :=
  (regular_isMax_iff k G C).trans (regular_isTop_iff k G C).symm

example : IsCompletelyAnisotropic k C ↔
    (CondensableAlgebraClass.mapFunctor (k := k) (repInclusion k G C)
      (repFullyFaithful k G C)).IsEquivalence :=
  (EquivariantObject.etale_equivalence_iff k G C).symm
