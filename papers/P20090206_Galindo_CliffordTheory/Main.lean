/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:29:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CliffordComparison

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
