/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PositiveRibbon
public import CatLib.FusionCategory.Dimension.UnitaryRibbon
public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.Unitary.PositiveStandard
public import CatLib.TensorCategory.Unitary.Twist

/-! # On braided and ribbon unitary fusion categories

César Galindo (2024). [Source](https://arxiv.org/abs/1209.2022v3)

Prove automatic unitarity of every braiding and existence and uniqueness of the unitary ribbon for the given dagger.

[Paper 50 · scope and proofs](../../docs/papers/Foundations.md#p50)
-/

open CategoryTheory CatLib

-- Theorem 3.2, Proposition 3.4 and Theorem 3.5.
#check CatLib.Unitary.automatic_braiding
#check CatLib.Unitary.squaredNorm_eq_fpDim_sq
#check CatLib.Unitary.pseudoUnitary
#check CatLib.Unitary.existsUnique_unitaryRibbon

#check RibbonStructure.parameterize
#check RibbonStructure.ribbonTorsor
#check pseudoUnitary_iff_existsUnique_positiveRibbon
#check IsUnitaryRibbon.unique
-- The twist is automatically unitary. Standard solutions compute the positive trace.
#check IsUnitaryIso.of_scalar_torsion
#check unitary_app_of_simple
#check RibbonStructure.twist_unitary
#check DualitySolution.closures_of_positive_dimension
#check FusionCenter.PositiveRibbon.hasStandardSolutions
#check isUnitaryRibbon_iff_positive
#check pseudoUnitary_iff_existsUnique_unitaryRibbon
#check existsUnique_unitaryRibbon_of_weaklyIntegral
