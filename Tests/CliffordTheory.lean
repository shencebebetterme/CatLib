/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:16:48 +08:00
-/
module

import CatLib.FusionCategory.Grading.CliffordComparison
import CatLib.TensorCategory.Grading.Clifford.UnitFactor
import CatLib.TensorCategory.Grading.Clifford.Product
import CatLib.TensorCategory.Grading.Clifford.StrongProduct
import CatLib.TensorCategory.Grading.Clifford.Theorem
import CatLib.Models.GradedVec.StrongCounterexample
import CatLib.TensorCategory.Grading.Clifford.ExactProduct
import CatLib.TensorCategory.Grading.Clifford.Functors

/-! # Clifford theory for tensor categories

César Galindo, [arXiv:0902.1088](https://arxiv.org/abs/0902.1088).
-/

open CatLib CatLib.FusionGrading

-- Theorem 1.5. The group acts on equivalence classes of submodules.
#print axioms simpleActionOrbit.minimal_iff
#print axioms Omega
#print axioms point_eq
#print axioms classAction
#print axioms class_pretransitive
#print axioms classStabilizer
#print axioms subgroup_orbit
#print axioms clifford
#print axioms cliffordComparison

-- Lemma 3.1. Only finite sums are taken in the product subcategory.
#print axioms IsStrong
#print axioms FiniteTensorCategory.invertible_of_rightInverse
#print axioms strong_iff
#print axioms IsStrong.faithful
#print axioms IsStrong.invertible
#print axioms factor_of_invertible

-- Proposition 4.2 on a simple neutral submodule.
#print axioms Translates
#print axioms Translates.total
#print axioms Translates.action
#print axioms Translates.dense
#print axioms SubcategoryAction.pairEvaluations
#print axioms Translates.product
#print axioms Translates.product_obj
#print axioms Translates.slices

-- Corollary 4.3. Translation preserves equivalence of submodules.
#print axioms orbitAction
#print axioms translate_eq
#print axioms orbit_pretransitive
#print axioms BalancedBifunctor.LeftSlices.compare
#print axioms Translates.compare
#print axioms onClasses_eq

-- Proof of Theorem 1.5(2). Induction works for every subgroup
-- containing the stabilizer of the actual neutral component.
#print axioms inertia_eq
#print axioms inertia_le
#print axioms block_indecomposable
#print axioms block_linear
#print axioms internalHom_mem
#print axioms BalancedBifunctor.Evaluations.relativeProduct
#print axioms SubcategoryAction.induction
#print axioms cliffordInduction
#print axioms cliffordInduction_obj
#print axioms cliffordSlices

-- Definition 1.3 gives one-sided inverses in the abelian setting.
#print axioms TensorGrading.Products
#print axioms TensorGrading.products_iff
#print axioms TensorGrading.Crossed.strong

-- Neutral submodules over arbitrary fields and induction for crossed gradings.
#print axioms TensorGrading.Strong.image_iff
#print axioms TensorGrading.Strong.minimal
#print axioms TensorGrading.Strong.irreducible
#print axioms TensorGrading.Strong.transitive
#print axioms TensorGrading.Strong.stabilizer_block
#print axioms TensorGrading.sectors
#print axioms TensorGrading.sector_act
#print axioms TensorGrading.Crossed.free_action
#print axioms BalancedBifunctor.Free.universal
#print axioms TensorGrading.Crossed.product

-- Theorem 3.8(1) with the product condition of Definition 1.3.
#print axioms BalancedBifunctor.Splitting.universal
#print axioms TensorGrading.GradedModule.slices
#print axioms TensorGrading.Strong.splitting
#print axioms TensorGrading.Strong.product

-- Proposition 4.2, Corollary 4.3 and Theorem 1.5 over arbitrary fields.
#print axioms BalancedBifunctor.Splitting.linear_universal
#print axioms BalancedBifunctor.Splitting.rex_universal
#print axioms TensorGrading.Strong.translate_product
#print axioms TensorGrading.Strong.relativeProduct
#print axioms TensorGrading.Strong.slices
#print axioms TensorGrading.Strong.compare
#print axioms TensorGrading.point_eq
#print axioms TensorGrading.Strong.classAction
#print axioms TensorGrading.Strong.on_point
#print axioms TensorGrading.Strong.class_transitive
#print axioms TensorGrading.Strong.stabilizer_iff
#print axioms TensorGrading.sector_iff
#print axioms TensorGrading.Strong.base_class
#print axioms TensorGrading.Strong.base_simple
#print axioms TensorGrading.Strong.clifford

-- Lemma 3.1 fails for nonrigid tensor categories under Definition 1.3.
#print axioms GradedVec.coarsen
#print axioms GradedVec.strong_of_factor
#print axioms GradedVec.unit_of_invertible
#print axioms Bicyclic.factor
#print axioms Bicyclic.counterexample

-- Projection adjunctions and exactness detection for induction.
#print axioms Topologizing.Decomposition.left
#print axioms Topologizing.Decomposition.right
#print axioms Topologizing.Decomposition.leftExact
#print axioms Topologizing.Decomposition.rightExact
#print axioms BalancedBifunctor.rex_of_linear
#print axioms TensorGrading.Strong.induction

-- Theorem 3.8(2). Restriction on exact graded module functors is an equivalence.
#print axioms TensorGrading.GradedModule.restriction
#print axioms TensorGrading.GradedModule.base_action
#print axioms TensorGrading.GradedModule.preserves_limits
#print axioms TensorGrading.GradedModule.preserves_parts
#print axioms TensorGrading.GradedModule.essSurj
#print axioms TensorGrading.GradedModule.full
#print axioms TensorGrading.GradedModule.faithful
#print axioms TensorGrading.GradedModule.functors
#print axioms TensorGrading.GradedModule.classes
#print axioms TensorGrading.GradedModule.classes_apply
