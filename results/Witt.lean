/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:48:38 +08:00
-/
module

public import CatLib.Witt
public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.FusionCategory.Signature.Minimal
public import CatLib.FusionCategory.Signature.Product
public import CatLib.FusionCategory.Unitarity.CentralizingPair
public import CatLib.FusionCategory.Unitarity.Morita
public import CatLib.FusionCategory.Witt.UnitaryCenter
public import CatLib.FusionCategory.Witt.UnitaryCondensation
public import CatLib.FusionCategory.Witt.UnitaryGenerators

/-! # Witt classes, Lagrangian algebras and anisotropic reduction -/

-- The generators are actual nondegenerate braided fusion categories over `k`.
-- Complementary embeddings exhibit a product on any Deligne model.
#check CatLib.Witt.Model
#check CatLib.Witt.Product.factorization
#check CatLib.WittGroup
#check CatLib.Witt.classOf
#check CatLib.Witt.existsUnique_descend
#check CatLib.Witt.of_equivalence

-- `[Vec] = 0`, `[C ⊠ D] = [C] + [D]`, `[Cʳᵉᵛ] = -[C]` and `[Z(B)] = 0`.
#check CatLib.Witt.vec_zero
#check CatLib.Witt.tensor_class
#check CatLib.Witt.reverse_class
#check CatLib.Witt.center_zero
#check CatLib.Witt.classOf_surjective

-- The center decomposition gives `[C] = [C_A⁰]`.
#check CatLib.Witt.Model.condensationProduct
#check CatLib.Witt.condensation

-- `C ≃ Z(B)` for some fusion category `B` iff `C` has a Lagrangian algebra.
-- A Lagrangian algebra in `C ⊠ Dʳᵉᵛ` gives `[C] = [D]`.
#check CatLib.Witt.IsCenter
#check CatLib.Witt.isCenter_iff_hasLagrangian
#check CatLib.Witt.zero_of_lagrangian
#check CatLib.Witt.class_eq_of_lagrangian_product

-- Proper condensation lowers `⌊FPdim(C)⌋₊`. Every class has a representative
-- in which the only connected étale algebra up to isomorphism is `𝟙`.
#check CatLib.IsCompletelyAnisotropic
#check CatLib.LocalModules.four_mul_globalFPDim_le
#check CatLib.Witt.wellFounded_condensation
#check CatLib.Witt.exists_anisotropic_reduction
#check CatLib.Witt.exists_anisotropic

/-! ## Cancellation and equality in the group -/

-- Every connected étale algebra in a category with a Lagrangian algebra
-- embeds into a Lagrangian algebra. This lets us cancel center factors.
#check CatLib.Witt.HasLagrangian.exists_embedding
#check CatLib.Witt.hasLagrangian_condense_iff
#check CatLib.Witt.Product.equivalence
#check CatLib.Witt.centerTensorProduct
#check CatLib.Witt.Product.localEquivalence
#check CatLib.Witt.Product.cancel_center

-- Fold a surface defect into a boundary of the product with the reverse.
#check CatLib.Witt.Product.hasLagrangian_iff_class_eq
#check CatLib.Witt.class_eq_iff_pseudoUnitary_commonCenter
#check CatLib.Witt.Product.hasLagrangian_iff_sphericalCenter
#check CatLib.Witt.surfaceDefects_of_deligne

-- For inputs and output in independent universes, the same criterion
-- uses the intrinsic Witt class and a spherical center in Type 1.
#check CatLib.NondegenerateBraidedFusion.wittClass_congr
#check CatLib.Witt.exists_folded_product
#check CatLib.Witt.folded_product_criterion

-- Equality is equivalent to `C ⊠ Dʳᵉᵛ ≃ Z(B)` and to stable equivalence.
#check CatLib.Witt.class_eq_iff_lagrangian_product
#check CatLib.Witt.class_eq_iff_isCenter
#check CatLib.Witt.class_eq_iff_commonCenter
#check CatLib.Witt.class_eq_iff_stablyEquivalent
#check CatLib.Witt.class_eq_zero_iff_hasLagrangian
#check CatLib.Witt.class_eq_zero_iff_isCenter
#check CatLib.Witt.anisotropic_unique
#check CatLib.Witt.exists_unique_anisotropic

/-! ## Unitarizability, Morita equivalence and maximal condensations over ℂ

A Hilbert model consists of a unitary fusion category and a linear tensor
equivalence. The pseudo-unitary subgroup is named `Signature.unitary`.
See [Unitarizability and Witt classes](../docs/UnitaryWitt.md).
-/

-- Full tensor embeddings, dominant central functors and generating pairs.
#check CatLib.GradedHilbert.UnitaryModel.of_embedding
#check CatLib.GradedHilbert.UnitaryModel.deligneProduct_iff
#check CatLib.TensorFunctor.UnitCrossing.unitaryImage
#check CatLib.TensorFunctor.UnitCrossing.unitaryModel
#check CatLib.TensorFunctor.unitaryModel_of_braided
#check CatLib.FusionImage.unitaryModel_iff_of_generating_pair

-- Connected étale algebras in unitarizable braided fusion categories.
#check CatLib.RightModules.unitaryModel
#check CatLib.RightModules.negativeUnitaryModel
#check CatLib.LocalModules.unitaryModel
#check CatLib.GradedHilbert.UnitaryModel.center_iff
#check CatLib.HaveEquivalentCenters.unitaryModel_iff
#check CatLib.AreCategoricallyMoritaEquivalent.unitaryModel_iff

-- Distinguish membership of a Witt class from a model of a given representative.
#check CatLib.Witt.unitarizableSubgroup
#check CatLib.Witt.mem_unitarizableSubgroup_iff
#check CatLib.Witt.unitarizableSubgroup_le
#check CatLib.Witt.weak_mem_unitarizable
#check CatLib.NondegenerateBraidedFusion.wittClass_eq_iff_local_anisotropic
#check CatLib.NondegenerateBraidedFusion.wittClass_mem_unitarizable_iff
#check CatLib.NondegenerateBraidedFusion.wittClass_mem_unitarizable_iff_local
#check CatLib.NondegenerateBraidedFusion.wittClass_mem_unitarizable_iff_exists_local
#check CatLib.NondegenerateBraidedFusion.wittClass_mem_unitary_iff_local
#check CatLib.NondegenerateBraidedFusion.wittClass_mem_unitary_iff_local_ribbon

-- Complementary embeddings in the center of a unitary fusion category.
#check CatLib.Witt.Product.pseudoUnitary_iff
#check CatLib.Witt.Product.unitaryModel_iff
#check CatLib.Witt.IsUnitaryCenter
#check CatLib.Witt.isUnitaryCenter_iff
#check CatLib.Witt.Product.isUnitaryCenter_iff
#check CatLib.Witt.class_eq_iff_unitary_commonCenter

/-! ## Multiplicative central charge over the complex numbers -/

-- For a positive ribbon structure, `ξ = (∑ i, θᵢ * dᵢ²) / √(∑ i, dᵢ²)`.
#check CatLib.FusionCenter.multiplicativeCentralCharge
#check CatLib.FusionCenter.multiplicativeCentralCharge_eq
#check CatLib.FusionCenter.multiplicativeCentralCharge_norm
#check CatLib.FusionCenter.PositiveRibbon
#check CatLib.FusionCenter.pseudoUnitary_iff_positiveRibbon
#check CatLib.FusionCenter.pseudoUnitary_center_iff
#check CatLib.FusionCenter.center_centralCharge
#check CatLib.Witt.Product.charge_mul
#check CatLib.Witt.Product.positive_eq_ribbon
#check CatLib.Witt.Product.ribbon_twistLevel
#check CatLib.Witt.Product.ribbon_integerGaussSumOver
#check CatLib.Witt.Product.higherCentralCharge_mul
#check CatLib.Witt.higherCentralCharge_mul_conj
#check CatLib.FusionCenter.PositiveRibbon.higherCentralCharge_eq
#check CatLib.Witt.charge_eq_of_class_eq
#check CatLib.Witt.charge_eq_one_of_class_zero

-- The normalized trace on local modules preserves positivity and `ξ(C_A⁰) = ξ(C)`.
#check CatLib.LocalModules.ribbonTrace_forget
#check CatLib.LocalModules.positiveRibbon
#check CatLib.Witt.Model.pseudoUnitary_rightModules
#check CatLib.Witt.charge_local

-- Order-two extensions and Galois conjugation of nondegenerate categories.
#check CatLib.BosonAlgebra.connectedEtale
#check CatLib.Witt.conjugate_classOf
#check CatLib.Witt.dimRoot_conjugate_of_class_eq
#check CatLib.Witt.pivotalCentralCharge_conjugate
#check CatLib.Witt.Product.pivotalCentralCharge_eq_mul
#check CatLib.Witt.SphericalChargeWithTrivialInvertibles.tensor
#check CatLib.Witt.exists_reverse_center
#check CatLib.Witt.pointed_of_twist_square
#check CatLib.Witt.class_zero_of_charge_one_of_four
#check CatLib.subsingleton_pivotal_of_trivial_invertibles
#check CatLib.spherical_of_trivial_center_invertibles
#check CatLib.Witt.FermionicFour.add
#check CatLib.Witt.FermionicFour.class_eq
#check CatLib.Witt.class_eq_of_charge_order_16
#check CatLib.Witt.exists_four_of_etale

-- Nontrivial charge bounds the dimension of any further condensation.
#check CatLib.LocalModules.exists_nontrivial_extension
#check CatLib.Witt.two_le_local_globalFPDim_of_charge_ne_one
#check CatLib.Witt.FermionicFour.anisotropic
#check CatLib.Witt.FermionicFour.not_anisotropic_of_class_eq
