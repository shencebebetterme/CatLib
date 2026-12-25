/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsMonoidal
public import CatLib.CategoryTheory.Abelian.ModuleEilenbergWatts
public import CatLib.CategoryTheory.Abelian.TensorPresentation
public import CatLib.CategoryTheory.Abelian.Watts.Bimodule
public import CatLib.CategoryTheory.Abelian.Watts.Evaluation

/-! # Intrinsic characterizations of some additive functors

Charles E. Watts (1960). [Source](https://doi.org/10.1090/S0002-9939-1960-0118757-0)

Prove the tensor and both Hom criteria for arbitrary rings, identify their scalar actions and extend the three comparisons to equivalences of categories.

[Paper 43 · scope and proofs](../../docs/papers/Foundations.md#p43)
-/

open CategoryTheory CatLib

-- The direct-sum criterion with arbitrary abelian target.
#check TensorPresentation.universal
#check ModuleEilenbergWatts.existsUnique_desc
#check ModuleEilenbergWatts.ofRightExact
#check FiniteEilenbergWatts.finite_eilenbergWatts
#check Watts.rmul_mul
#check Watts.rmul_element
#check Watts.rightAction
#check Watts.tensorAction
#check Watts.transpose_apply
#check Watts.transpose_bijective
#check Watts.tensorAdjunction
#check Watts.tensorAdjunction_apply
#check Watts.Cocontinuous
#check Watts.Cocontinuous.additive
#check Watts.left_iff
#check Watts.tensor_iff

-- The comparison for a right module object and its pure tensors.
#check Watts.tensor
#check Watts.tensorHom
#check Watts.tensor_cocontinuous
#check Watts.tensorComparison
#check Watts.exists_tensor_iff
#check Watts.tensorIso
#check Watts.pureTensor
#check Watts.balanced
#check Watts.natural
#check Watts.tensorIso_pure
#check Watts.tensorHom_apply
#check Watts.tensor_ext
#check Watts.universal
#check Watts.regularIso
#check Watts.regularIso_comm

-- Left exactness and products. Products in the opposite category are direct sums.
#check Watts.Continuous
#check Watts.continuous_iff
#check Watts.right_iff
#check Watts.module_right_iff
#check Watts.op_right_iff
#check Watts.Continuous.additive
#check Watts.evalOne
#check Watts.evalOne_rmul

-- The two Hom criteria with the action of the output ring.
#check Watts.homFrom_smul
#check Watts.homFrom_continuous
#check Watts.homFromEquiv_apply
#check Watts.homFromIso
#check Watts.homFrom_iff
#check Watts.covariant
#check Watts.homTo_smul
#check Watts.homTo_continuous
#check Watts.leftAction
#check Watts.homToIso
#check Watts.homTo_iff
#check Watts.contravariant
#check Watts.groups
#check Watts.groupsOp

-- Explicit coefficients by evaluation on R.
#check Watts.inputAction
#check Watts.coefficient
#check Watts.coefficient_smul
#check Watts.coefficientEquiv
#check Watts.represent_apply
#check Watts.represent_iff
#check Watts.bimodule
#check Watts.outputAction
#check Watts.moduleIso
#check Watts.moduleIso_apply
#check Watts.moduleIso_iff

-- The three comparisons on natural transformations and coefficients.
#check Watts.yoneda_app
#check Watts.yonedaFullyFaithful
#check Watts.contravariantEquivalence
#check Watts.coyoneda_app
#check Watts.coyonedaFullyFaithful
#check Watts.covariantEquivalence
#check Watts.natTrans_ext
#check Watts.existsUnique_extension
#check Watts.evaluation
#check Watts.evaluationFullyFaithful
#check Watts.evaluationIso
#check Watts.tensorEquivalence
