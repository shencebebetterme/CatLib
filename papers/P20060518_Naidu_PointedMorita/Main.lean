/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:23:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.MoritaCriterion
public import CatLib.FusionCategory.Pointed.ConjugateAlgebra
public import CatLib.GroupTheory.Naidu.FiberProduct
public import CatLib.FusionCategory.Pointed.DualGenerators
public import CatLib.FusionCategory.Pointed.CosetPresentation
public import CatLib.FusionCategory.Pointed.GroupCriterion

/-! # Categorical Morita equivalence for group-theoretical categories

Deepak Naidu, [arXiv:math/0605530v2](https://arxiv.org/abs/math/0605530v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Theorem 3.4. Count invertibles and test the translated subgroup multiplication.
#check character_count
#check pointed_iff_card_units
#check GroupTheoreticalCategory.card_units
#check GroupTheoreticalCategory.card_units_mul_indices
#check GroupTheoreticalCategory.globalFPDim
#check GroupTheoreticalCategory.pointed_iff
#check SubgroupDatum.translated_cochain
#check Admissible
#check pointed_dual_iff
#check pointed_dual_iff_scalar

-- Corollary 4.3 and Theorem 4.5. Section, crossed product and based ring.
#check normalizerQuotient
#check Admissible.extension
#check ExtensionH2.factor_cocycle
#check ExtensionH2.factor_change
#check Admissible.dualGroup
#check Admissible.dualGroupEquiv
#check Admissible.labels
#check Admissible.degree
#check Admissible.dualCategorification
#check Admissible.dualGrothendieckRing

-- Theorem 4.9. Ratio of the two triple products.
#check Categorification.productBasis
#check Categorification.productScalar
#check Categorification.productScalar_spec
#check Categorification.productScalar_cocycle
#check Categorification.productScalar_equivalence
#check Admissible.dualAssociator
#check Admissible.dualAssociator_cocycle
#check Admissible.dual_equivalence

-- Theorem 5.8 and the criterion for braided equivalence of the centers.
#check morita_iff_dual_group
#check centers_iff_dual_group

-- Section 4 in coset coordinates.
#check Naidu.Section.κ
#check Naidu.Section.factor
#check Naidu.Data
#check Naidu.Data.rescale
#check Naidu.Data.normalized_rep
#check Naidu.Data.scalar_gauge
#check Naidu.Data.scalar_cocycle
#check Naidu.Data.eta_relation
#check Naidu.Data.tildeν_cocycle
#check Naidu.Data.tildeν_product
#check Naidu.Data.ν
#check Naidu.Data.ρ
#check Naidu.Data.zeta_formula
#check Naidu.Data.factor_cocycle
#check Naidu.Data.rho_mul
#check Naidu.Data.varpi_eq
#check Naidu.Data.varpi_gauge
#check Naidu.Data.varpi_cocycle
#check Naidu.Data.pairing
#check Naidu.Data.coordinates
#check Naidu.Data.coordinates_mul
#check Naidu.Biset.data
#check Naidu.prism_law
#check Naidu.Section.correction_law
#check Naidu.Fiber.gauge
#check Naidu.Fiber.transport
#check Naidu.Fiber.data
#check Naidu.Fiber.pairing
#check Naidu.Fiber.subgroup

-- Recover the fiber product cochain from the subgroup bimodules.
#check Bimodule.projection_triple
#check Bimodule.projection_generator
#check Bimodule.projection_of_free
#check Categorification.productScalar_inv
#check Naidu.scalar_relation
#check Naidu.Generators.fiber
#check GroupTheoreticalCategory.projection_isIso
#check GroupTheoreticalCategory.product_ne_zero
#check GroupTheoreticalCategory.product_scalar
#check Admissible.product_assoc
#check Admissible.projection
#check Admissible.support
#check Admissible.generators
#check Admissible.fiber

-- Theorems 4.5 and 4.9 in coset coordinates for normalized input.
#check GroupTheoreticalCategory.character_actions
#check GroupTheoreticalCategory.coordinate_product
#check Admissible.product_comparison
#check Admissible.commutator
#check Admissible.stabilizer_product
#check Admissible.cosetData
#check Admissible.pairing_character
#check Admissible.pairing_bijective
#check Admissible.coset_restriction
#check Admissible.cosetLabels
#check Admissible.cosetLabels_mul
#check Admissible.coset_class
#check Admissible.coset_equivalence

-- Theorem 5.8 and Corollary 5.9 using only groups and cochains.
#check Naidu.Section.extend_primitive
#check Naidu.Data.changeModule
#check Naidu.Input
#check Naidu.Input.multiply
#check Naidu.Input.varpi
#check Naidu.Input.Presents
#check Naidu.Data.realize_eta
#check Naidu.Data.realize
#check Naidu.Data.recognition
#check Naidu.Input.conjugation
#check Naidu.Criterion
#check SubgroupDatum.input_admissible
#check SubgroupDatum.input_recognition
#check morita_iff_coset
#check centers_iff_coset
#check doubles_iff_coset
#check groups_iff_coset
