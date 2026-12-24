/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.LocalDescent
public import CatLib.TensorCategory.Center.Bimodule.CentralAlgebra
public import CatLib.TensorCategory.Center.Bimodule.Covers
public import CatLib.TensorCategory.Center.Bimodule.Linear
public import CatLib.TensorCategory.Center.Schauenburg.Rigid
public import CatLib.TensorCategory.Center.Schauenburg.TensorFormula

/-! # The monoidal center construction and bimodules

Peter Schauenburg (2001). [Source](https://doi.org/10.1016/S0022-4049%2800%2900040-2)

Compare the center with the center of bimodules by faithfully flat descent, and identify the center of right modules with local modules over a commutative central algebra.

[Paper 18 · scope and proofs](../../docs/papers/Morita.md#p18)
-/

open CategoryTheory CatLib

-- Bimodules over an arbitrary algebra. Induction is braided before
-- imposing flatness. Its monoidal comparisons act on the generators.
#check BimoduleCenter.inducedModule
#check BimoduleCenter.induce
#check BimoduleCenter.induction_presents
#check BimoduleCenter.inductionFunctor
#check BimoduleCenter.map_eq
#check BimoduleCenter.braided
#check BimoduleCenter.unit_generator
#check BimoduleCenter.tensor_generator

-- Free bimodule tests produce the coaction and the inverse on generators.
#check BimoduleCenter.test_eval
#check BimoduleCenter.test_product
#check BimoduleCenter.coaction
#check BimoduleCenter.counit
#check BimoduleCenter.coassociativity
#check BimoduleCenter.fixed_left
#check BimoduleCenter.fixed_right
#check BimoduleCenter.fixedEqualizer
#check BimoduleCenter.recovered_swap
#check BimoduleCenter.recovered_isIso
#check BimoduleCenter.Presents.homEquiv
#check BimoduleCenter.fullyFaithful
#check BimoduleCenter.fullyFaithfulFlat

-- The unit insertion in the middle can be checked on epimorphic covers.
-- With the global test, the chosen inverse takes actual coinvariants.
#check BimoduleCenter.UnitCovers
#check BimoduleCenter.recovered_product_cover
#check BimoduleCenter.coverEquivalence
#check BimoduleCenter.MiddleMono
#check BimoduleCenter.middle_of_split
#check BimoduleCenter.descentFunctor
#check BimoduleCenter.descent_map
#check BimoduleCenter.comparison_generator
#check BimoduleCenter.equivalence
#check BimoduleCenter.linearEquivalence

-- One-sided faithful flatness and the rigid specializations.
#check BimoduleCenter.braidedBaseEquivalence
#check BimoduleCenter.centralAlgebraEquivalence
#check BimoduleCenter.rigidEquivalence
#check BimoduleCenter.monicEquivalence
#check BimoduleCenter.nonzeroEquivalence
#check BimoduleCenter.nonzeroLinearEquivalence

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
