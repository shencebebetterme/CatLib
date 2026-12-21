/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:29:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CliffordComparison
public import CatLib.TensorCategory.Grading.Clifford.UnitFactor
public import CatLib.TensorCategory.Grading.Clifford.Product
public import CatLib.TensorCategory.Grading.Clifford.StrongProduct
public import CatLib.TensorCategory.Grading.Clifford.Theorem
public import CatLib.Models.GradedVec.StrongCounterexample
public import CatLib.TensorCategory.Grading.Clifford.ExactProduct
public import CatLib.TensorCategory.Grading.Clifford.Functors

/-! # Clifford theory for tensor categories

César Galindo, [arXiv:0902.1088](https://arxiv.org/abs/0902.1088).
-/

open CatLib CatLib.FusionGrading

-- Theorem 1.5. The group acts on equivalence classes of submodules.
#check simpleActionOrbit.minimal_iff
#check Omega
#check point_eq
#check classAction
#check class_pretransitive
#check classStabilizer
#check subgroup_orbit
#check clifford
#check cliffordComparison

-- Lemma 3.1. Only finite sums are taken in the product subcategory.
#check IsStrong
#check FiniteTensorCategory.invertible_of_rightInverse
#check strong_iff
#check IsStrong.faithful
#check IsStrong.invertible
#check factor_of_invertible

-- Proposition 4.2 on a simple neutral submodule.
#check Translates
#check Translates.total
#check Translates.action
#check Translates.dense
#check SubcategoryAction.pairEvaluations
#check Translates.product
#check Translates.product_obj
#check Translates.slices

-- Corollary 4.3. Translation preserves equivalence of submodules.
#check orbitAction
#check translate_eq
#check orbit_pretransitive
#check BalancedBifunctor.LeftSlices.compare
#check Translates.compare
#check onClasses_eq

-- Proof of Theorem 1.5(2). Induction works for every subgroup
-- containing the stabilizer of the actual neutral component.
#check inertia_eq
#check inertia_le
#check block_indecomposable
#check block_linear
#check internalHom_mem
#check BalancedBifunctor.Evaluations.relativeProduct
#check SubcategoryAction.induction
#check cliffordInduction
#check cliffordInduction_obj
#check cliffordSlices

-- Definition 1.3 gives one-sided inverses in the abelian setting.
#check TensorGrading.Products
#check TensorGrading.products_iff
#check TensorGrading.Crossed.strong

-- Neutral submodules over arbitrary fields and induction for crossed gradings.
#check TensorGrading.Strong.image_iff
#check TensorGrading.Strong.minimal
#check TensorGrading.Strong.irreducible
#check TensorGrading.Strong.transitive
#check TensorGrading.Strong.stabilizer_block
#check TensorGrading.sectors
#check TensorGrading.sector_act
#check TensorGrading.Crossed.free_action
#check BalancedBifunctor.Free.universal
#check TensorGrading.Crossed.product

-- Theorem 3.8(1) with the product condition of Definition 1.3.
#check BalancedBifunctor.Splitting.universal
#check TensorGrading.GradedModule.slices
#check TensorGrading.Strong.splitting
#check TensorGrading.Strong.product

-- Proposition 4.2, Corollary 4.3 and Theorem 1.5 over arbitrary fields.
#check BalancedBifunctor.Splitting.linear_universal
#check BalancedBifunctor.Splitting.rex_universal
#check TensorGrading.Strong.translate_product
#check TensorGrading.Strong.relativeProduct
#check TensorGrading.Strong.slices
#check TensorGrading.Strong.compare
#check TensorGrading.point_eq
#check TensorGrading.Strong.classAction
#check TensorGrading.Strong.on_point
#check TensorGrading.Strong.class_transitive
#check TensorGrading.Strong.stabilizer_iff
#check TensorGrading.sector_iff
#check TensorGrading.Strong.base_class
#check TensorGrading.Strong.base_simple
#check TensorGrading.Strong.clifford

-- Lemma 3.1 fails for nonrigid tensor categories under Definition 1.3.
#check GradedVec.coarsen
#check GradedVec.strong_of_factor
#check GradedVec.unit_of_invertible
#check Bicyclic.factor
#check Bicyclic.counterexample

-- Projection adjunctions and exactness detection for induction.
#check Topologizing.Decomposition.left
#check Topologizing.Decomposition.right
#check Topologizing.Decomposition.leftExact
#check Topologizing.Decomposition.rightExact
#check BalancedBifunctor.rex_of_linear
#check TensorGrading.Strong.induction

-- Theorem 3.8(2). Restriction on exact graded module functors is an equivalence.
#check TensorGrading.GradedModule.restriction
#check TensorGrading.GradedModule.base_action
#check TensorGrading.GradedModule.preserves_limits
#check TensorGrading.GradedModule.preserves_parts
#check TensorGrading.GradedModule.essSurj
#check TensorGrading.GradedModule.full
#check TensorGrading.GradedModule.faithful
#check TensorGrading.GradedModule.functors
#check TensorGrading.GradedModule.classes
#check TensorGrading.GradedModule.classes_apply
