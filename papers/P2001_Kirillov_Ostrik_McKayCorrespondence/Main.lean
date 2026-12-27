/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchNormalization
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.LocalModuleData
public import CatLib.FusionCategory.Witt.ChargeInvariant

/-! # On a q-analog of the McKay correspondence and the ADE classification of sl₂ conformal field theories

Alexander Kirillov Jr. and Viktor Ostrik (2001). [Source](https://arxiv.org/abs/math/0101219v3)

Prove modularity, both branching identities and compatible normalizations for twist-free rigid algebras.

[Paper 19 · scope and proofs](../../docs/papers/Morita.md#p19)
-/

open CatLib

-- Theorems 4.1 and 4.5. A twist-free connected étale algebra gives
-- modular local modules. Their restriction matrix satisfies `T * B = B * T₀`.
#check LocalModules.twist_restriction_matrix
#check LocalModules.modular
#check LocalModules.globalFPDim
#check Witt.charge_local

-- Theorems 4.1 and 4.5 for arbitrary complex ribbon dimensions.
#check LocalModules.etale_of_rigid
#check LocalModules.ribbonScalarDim_eq_div
#check LocalModules.sMatrix_restriction_over
#check LocalModules.modularData
#check LocalModules.normalized_modular_action
#check LocalModules.branch_induction
#check LocalModules.sMatrix_restriction
#check LocalModules.branch_dimension_sum
#check LocalModules.branch_normalization
#check LocalModules.gaussSum_restriction
#check LocalModules.globalDimension_restriction
#check LocalModules.charge_restriction
#check FusionCenter.positiveTwist_relations
#check LocalModules.local_roots
#check LocalModules.normalized_branching
#check LocalModules.branching_of_rigid
