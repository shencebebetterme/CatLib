/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.FactorizableCriterion
public import CatLib.Modular.MugerCriterion
public import CatLib.FusionCategory.Center.CoendCriterion
public import CatLib.TensorCategory.Braided.JoinImage
public import CatLib.TensorCategory.Braided.CentralizerDimension

/-! # Non-degeneracy conditions for braided finite tensor categories

Kenichi Shimizu (2016). [Source](https://arxiv.org/abs/1602.06534v2)

Prove all four nondegeneracy conditions equivalent and establish both Müger centralizer formulas for braided finite tensor categories over algebraically closed fields.

[Paper 04 · scope and proofs](../../docs/papers/Modular.md#p04)
-/

open CatLib CatLib.FusionCenter

-- Theorem 1.1. The pairing belongs to the coend of Xᘁ ⊗ X.
#check hasCoend_of_finiteTensor
#check existsUnique_coendPairing
#check coendPairing_spec
#check shimizu_tfae
#check isFactorizable_iff_isIso_pairingTranspose
#check isFactorizable_iff_bijective_pairingMap
#check isMugerNondegenerate_of_injective_pairingMap
#check isUnimodular_of_injective_pairingMap
#check RibbonStructure.isModular_iff_isIso_pairingTranspose
#check RibbonStructure.isModular_iff_injective_pairingMap
#check RibbonStructure.isModular_iff_isFactorizable

-- The same criteria for any universal family and any factorization functor.
#check exists_rightCoendPairing
#check exists_leftCoendPairing
#check TensorCategory.exists_factorizationFunctor
#check centerLift_isFactorizationFunctor
#check TensorCategory.IsFactorizationFunctor.centerLiftIso
#check TensorCategory.IsFactorizationFunctor.isEquivalence_iff_isFactorizable
#check TensorCategory.exists_factorizationEquivalence_iff_muger
#check TensorCategory.IsRightCoendPairing.shimizu_tfae
#check TensorCategory.IsLeftCoendPairing.weaklyFactorizable_iff_muger

-- The implication (2) ⇒ (4) also holds over a field that is not algebraically closed.
#check DeligneTensorProduct.jointlyEpic_of_swap
#check DeligneTensorProduct.sum_of_swap
#check trivialMuger_of_fullyFaithful
#check trivialMuger_of_factorizable
-- Theorem 4.2, (2) ↔ (4) in the fusion case. The canonical functor
-- `C ⊠ Cʳᵉᵛ ⥤ Z(C)` is an equivalence exactly for trivial Müger center.
#check isFactorizable_iff_muger
#check RibbonStructure.isModular_iff_isMugerNondegenerate_over

-- Theorem 4.2 in the finite tensor case, arbitrary characteristic.
#check section_tensor
#check sections_disjoint
#check factorizable_of_trivialMuger
#check isFactorizable_iff_muger_finite
#check factorizable_iff_fullyFaithful

-- Shimizu, Lemma 4.8 and Theorem 4.9.
#check FiniteFactorization.exact_of_exhaustion
#check FiniteFactorization.dimension_of_exhaustion
#check IsTensorSubcategory.fpDimension
#check IsTensorSubcategory.fpDimension_inclusion
#check IsTensorSubcategory.meet
#check IsTensorSubcategory.join
#check IsTensorSubcategory.join_le
#check IsTensorSubcategory.dimension_of_image
#check IsTensorSubcategory.join_dimension_of_closed
#check IsTensorSubcategory.join_dimension
#check IsTensorSubcategory.image_join_dimension
#check RelativeCenter.common_eq
#check RelativeCenter.centralizer_tensor
#check RelativeCenter.sections_exhaust
#check RelativeCenter.centralizer_dimension
#check RelativeCenter.double_centralizer
#check FusionCenter.positivePart_dim
#check FusionCenter.negativePart_dim
#check FusionCenter.section_intersection
#check FusionCenter.section_join_centralizer
#check IsTensorSubcategory.muger_tensor
#check IsTensorSubcategory.centralizer_dimension
#check IsTensorSubcategory.double_centralizer
