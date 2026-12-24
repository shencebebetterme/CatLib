/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.LocalDescent
public import CatLib.TensorCategory.Center.Schauenburg.Rigid
public import CatLib.TensorCategory.Center.Schauenburg.TensorFormula

/-! # The monoidal center construction and bimodules

Peter Schauenburg (2001). [Source](https://doi.org/10.1016/S0022-4049%2800%2900040-2)

Recover the center of right modules from local modules over any commutative algebra in the center.

[Paper 18 · scope and proofs](../../docs/papers/Morita.md#p18)
-/

open CategoryTheory CatLib

-- §4. Tensor preservation in the base gives the corresponding colimits
-- and tensor preservation in the center.
#check Center.TensorColimits.createsShape
#check Center.TensorColimits.hasSize
#check Center.TensorColimits.leftSize
#check Center.TensorColimits.rightSize

-- Pass between algebras for the monad (− ⊗ A) and ordinary right modules.
-- Both sides carry their own coequalizer tensor product.
#check Schauenburg.unitIso
#check Schauenburg.tensor_fac
#check Schauenburg.underlying_quotient
#check Schauenburg.tensor_isIso
#check Schauenburg.commutes
#check Schauenburg.algebraEquivalence
#check Schauenburg.modelMonoidal
#check Schauenburg.model_tensor

-- The underlying functor keeps each carrier, action and morphism.
-- On the quotient it recovers the original crossing.
#check Schauenburg.toLocal
#check Schauenburg.module_carrier
#check Schauenburg.module_action
#check Schauenburg.module_map
#check Schauenburg.module_crossing
#check Schauenburg.moduleEquivalence
#check Schauenburg.module_tensor
#check Schauenburg.module_unit

-- For a commutative algebra A in Z(C), the braided equivalence
-- Z(C_A) ≃ Z(C)⁰_A. No braiding is required on C.
#check Schauenburg.centralEquivalence
#check Schauenburg.equivalence
#check Schauenburg.linearEquivalence
#check Schauenburg.rigidEquivalence
#check Schauenburg.rigidLinearEquivalence

-- Corollary 4.5. For the positive lift A⁺ in a braided base, give
-- the original descent functor a preimage at every central module.
#check CentralCondensation.preimage
#check CentralCondensation.preimage_crossing
#check CentralCondensation.recover
#check CentralCondensation.toCenter_isEquivalence
#check CentralCondensation.positiveEquivalence
#check CentralCondensation.linearPositiveEquivalence

-- The connected étale specialization and its dimension argument.
#check CentralCondensation.centralAlgebra_connectedEtale
#check CentralCondensation.localCenterEquivalence
