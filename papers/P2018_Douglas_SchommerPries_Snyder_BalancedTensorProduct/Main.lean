/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteRelativeDeligne
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
public import CatLib.TensorCategory.Module.RelativeDeligneExact
public import CatLib.TensorCategory.Module.BalancedRightExact
public import CatLib.TensorCategory.Module.RelativeDeligneHom
public import CatLib.TensorCategory.Module.RelativeDeligneAdjunction

/-! # The balanced tensor product of module categories

Christopher L. Douglas, Christopher Schommer-Pries and Noah Snyder (2018). [Source](https://arxiv.org/abs/1406.4204v3)

Construct finite balanced products for right exact actions, compute Hom spaces of exterior pairs and prove exactness of induced functors.

[Paper 15 · scope and proofs](../../docs/papers/Morita.md#p15)
-/

open CatLib

-- Corollary 2.26 and Theorem 3.3 (1)–(2). Only right exact orbits are assumed.
#check actionRight_preservesFiniteLimits
#check LinearModuleCategory.ofRightExact
#check RelativeDeligneTensorProduct.exists_finite_bimoduleModel_of_rightExact
#check RelativeDeligneTensorProduct.exists_finite_bimoduleModel
#check LeftActionModules.bimoduleComparison
#check RelativeDeligneTensorProduct.finiteAbelian

-- (3) Exact slices and the linear Hom formula in an arbitrary realization.
#check RelativeDeligneTensorProduct.exterior_biexact
#check RelativeDeligneTensorProduct.exterior_biexact_of_rightExact
#check RelativeDeligneTensorProduct.exteriorHomLinearEquiv
#check RelativeDeligneTensorProduct.exists_exteriorHom_of_rightExact

-- (4) The two adjunctions induce an adjunction on balanced products.
#check RelativeDeligneTensorProduct.pairAdjunction
#check RelativeDeligneTensorProduct.mapModuleFunctors_exact
