/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:57:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad

/-! # Hopf polyads

Alain Bruguières, [arXiv:1511.04639v2](https://arxiv.org/abs/1511.04639v2).
-/

open CatLib

-- Section 1. Reflexive coequalizers and transitive coalgebras.
#check ReflexiveQuotient.map
#check ReflexiveQuotient.split
#check ReflexiveQuotient.iso
#check Polyad.transitive_cofork
#check Polyad.transitive_right

-- Section 2. Polyads and the lift (Propositions 2.10 and 2.12).
#check Polyad
#check Polyad.diag
#check Polyad.Module
#check Polyad.ActionType
#check Polyad.Exact
#check Polyad.presentation
#check Polyad.arrow
#check Polyad.descend
#check Polyad.compose
#check Polyad.lift_assoc
#check Polyad.lift
#check Polyad.lift_unit
#check Polyad.flatten
#check Polyad.sharp
#check Polyad.moduleEquivalence

-- Proposition 2.14. The comonoidal lift and its module equivalence.
#check Polyad.Comonoidal
#check Polyad.diagBimonad
#check Polyad.liftComonoidal
#check Polyad.map_quotient
#check Polyad.liftExact
#check Polyad.fiberTensorExact
#check Polyad.Module.monoidal
#check Polyad.flattenMonoidal

-- Theorems 2.20 and 2.22.
#check Polyad.leftFusion
#check Polyad.rightFusion
#check Polyad.left_projection
#check Polyad.right_projection
#check Polyad.left_split
#check Polyad.right_split
#check Polyad.lift_leftHopf
#check Polyad.lift_rightHopf
#check Polyad.lift_hopf
#check Polyad.Transitive
#check Polyad.fundamental_left
#check Polyad.fundamental_right
#check Polyad.fundamental

-- Specialization to the one-object groupoid.
#check Polyad.ActionType.action
#check Polyad.ActionType.monoidalAction
#check Polyad.ActionType.map_iso
#check Polyad.ActionType.equivalence
#check Polyad.ActionType.equivariantCore

-- Section 8. Existence and exactness of the component coends.
#check TensorGrading
#check TensorGrading.pieces
#check TensorGrading.left_dual
#check TensorGrading.right_dual
#check TensorGrading.LocallyBounded
#check HopfDouble.finite_universal
#check HopfDouble.Universal.isColimit
#check HopfDouble.Relative.preserves
#check TensorGrading.centralizer

-- Theorem 8.1(1). Left and right Hopf properties.
#check GradedCentralizer.polyad
#check GradedCentralizer.comonoidal
#check GradedCentralizer.cross_iso
#check GradedCentralizer.left_fusion
#check GradedCentralizer.pull_bijective
#check GradedCentralizer.right_fusion
#check TensorGrading.hopf_polyad

-- Theorem 8.1(2). The center and the relative center.
#check GradedCentralizer.action_mul
#check GradedCentralizer.extend_tensor
#check GradedCentralizer.centerEquivalence
#check GradedCentralizer.fromCenterMonoidal
#check TensorGrading.neutral_support
#check GradedCentralizer.relativeEquivalence
#check GradedCentralizer.fromRelativeMonoidal

-- Theorem 8.1(3–4). Faithful gradings.
#check GradedCentralizer.transitive
#check GradedCentralizer.lifted_action
#check GradedCentralizer.tensorAction
#check GradedCentralizer.equivariantization
#check GradedCentralizer.equivariantizationMonoidal
#check TensorGrading.graded_center
