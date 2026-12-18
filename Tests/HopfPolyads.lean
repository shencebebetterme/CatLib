/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:57:39 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.Polyad

/-! # Hopf polyads

Alain Bruguières, [arXiv:1511.04639v2](https://arxiv.org/abs/1511.04639v2).
-/

open CatLib

-- Section 1. Reflexive coequalizers and transitive coalgebras.
#print axioms ReflexiveQuotient.map
#print axioms ReflexiveQuotient.split
#print axioms ReflexiveQuotient.iso
#print axioms Polyad.transitive_cofork
#print axioms Polyad.transitive_right

-- Section 2. Polyads and the lift (Propositions 2.10 and 2.12).
#print axioms Polyad
#print axioms Polyad.diag
#print axioms Polyad.Module
#print axioms Polyad.ActionType
#print axioms Polyad.Exact
#print axioms Polyad.presentation
#print axioms Polyad.arrow
#print axioms Polyad.descend
#print axioms Polyad.compose
#print axioms Polyad.lift_assoc
#print axioms Polyad.lift
#print axioms Polyad.lift_unit
#print axioms Polyad.flatten
#print axioms Polyad.sharp
#print axioms Polyad.moduleEquivalence

-- Proposition 2.14. The comonoidal lift and its module equivalence.
#print axioms Polyad.Comonoidal
#print axioms Polyad.diagBimonad
#print axioms Polyad.liftComonoidal
#print axioms Polyad.map_quotient
#print axioms Polyad.liftExact
#print axioms Polyad.fiberTensorExact
#print axioms Polyad.Module.monoidal
#print axioms Polyad.flattenMonoidal

-- Theorems 2.20 and 2.22.
#print axioms Polyad.leftFusion
#print axioms Polyad.rightFusion
#print axioms Polyad.left_projection
#print axioms Polyad.right_projection
#print axioms Polyad.left_split
#print axioms Polyad.right_split
#print axioms Polyad.lift_leftHopf
#print axioms Polyad.lift_rightHopf
#print axioms Polyad.lift_hopf
#print axioms Polyad.Transitive
#print axioms Polyad.fundamental_left
#print axioms Polyad.fundamental_right
#print axioms Polyad.fundamental

-- Specialization to the one-object groupoid.
#print axioms Polyad.ActionType.action
#print axioms Polyad.ActionType.monoidalAction
#print axioms Polyad.ActionType.map_iso
#print axioms Polyad.ActionType.equivalence
#print axioms Polyad.ActionType.equivariantCore

-- Section 8. Existence and exactness of the component coends.
#print axioms TensorGrading
#print axioms TensorGrading.pieces
#print axioms TensorGrading.left_dual
#print axioms TensorGrading.right_dual
#print axioms TensorGrading.LocallyBounded
#print axioms HopfDouble.finite_universal
#print axioms HopfDouble.Universal.isColimit
#print axioms HopfDouble.Relative.preserves
#print axioms TensorGrading.centralizer

-- Theorem 8.1(1). Left and right Hopf properties.
#print axioms GradedCentralizer.polyad
#print axioms GradedCentralizer.comonoidal
#print axioms GradedCentralizer.cross_iso
#print axioms GradedCentralizer.left_fusion
#print axioms GradedCentralizer.pull_bijective
#print axioms GradedCentralizer.right_fusion
#print axioms TensorGrading.hopf_polyad

-- Theorem 8.1(2). The center and the relative center.
#print axioms GradedCentralizer.action_mul
#print axioms GradedCentralizer.extend_tensor
#print axioms GradedCentralizer.centerEquivalence
#print axioms GradedCentralizer.fromCenterMonoidal
#print axioms TensorGrading.neutral_support
#print axioms GradedCentralizer.relativeEquivalence
#print axioms GradedCentralizer.fromRelativeMonoidal

-- Theorem 8.1(3–4). Faithful gradings.
#print axioms GradedCentralizer.transitive
#print axioms GradedCentralizer.lifted_action
#print axioms GradedCentralizer.tensorAction
#print axioms GradedCentralizer.equivariantization
#print axioms GradedCentralizer.equivariantizationMonoidal
#print axioms TensorGrading.graded_center
