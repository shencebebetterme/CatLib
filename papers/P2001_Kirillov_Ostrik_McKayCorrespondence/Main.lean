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
public import CatLib.Models.SlTwo.QuantumRibbon

/-! # On a q-analog of the McKay correspondence and the ADE classification of sl₂ conformal field theories

Alexander Kirillov Jr. and Viktor Ostrik (2001). [Source](https://arxiv.org/abs/math/0101219v3)

Prove modularity, both branching identities and compatible normalizations for twist-free rigid algebras.
Classify connected étale algebras in the complex SU(2) model.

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

-- For complex SU(2) at positive level k, the spin-½ graph on all simple right modules
-- of a connected étale algebra has type A, even D, E₆ or E₈ and Coxeter number k+2.
-- Each such diagram occurs. The rank counts all simple right modules, including
-- those that are not local. It determines the algebra up to isomorphism.
#check SlTwo.SU2.extension_realization_iff
#check SlTwo.SU2.extensionClassesEquiv
#check SlTwo.SU2.mon_iso_iff_module_rank
#check SlTwo.SU2.extensionToModuleClass_of
#check SlTwo.SU2.mem_range_extensionToModuleClass

-- At the principal parameter use the braiding and twist transported
-- to the tilting quotient by the tensor equivalence with SU(2).
#check QuantumSL2.Weyl.Principal.extensionClassesEquiv
#check QuantumSL2.Weyl.Principal.twist_simpleObject
#check QuantumSL2.Weyl.Principal.twist_etale
#check QuantumSL2.Weyl.Principal.E8.etale
#check QuantumSL2.Weyl.Principal.E8.mult
#check QuantumSL2.Weyl.Principal.E8.twist
