/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:23:29 +08:00
-/
import CatLib.FusionCategory.Pointed.MoritaCriterion
import CatLib.FusionCategory.Pointed.ConjugateAlgebra
import CatLib.GroupTheory.Naidu.FiberProduct
import CatLib.FusionCategory.Pointed.DualGenerators
import CatLib.FusionCategory.Pointed.CosetPresentation
import CatLib.FusionCategory.Pointed.GroupCriterion

/-! # Categorical Morita equivalence for group-theoretical categories

Deepak Naidu, [arXiv:math/0605530v2](https://arxiv.org/abs/math/0605530v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Theorem 3.4. Count invertibles and test the translated subgroup multiplication.
#print axioms character_count
#print axioms pointed_iff_card_units
#print axioms GroupTheoreticalCategory.card_units
#print axioms GroupTheoreticalCategory.card_units_mul_indices
#print axioms GroupTheoreticalCategory.globalFPDim
#print axioms GroupTheoreticalCategory.pointed_iff
#print axioms SubgroupDatum.translated_cochain
#print axioms Admissible
#print axioms pointed_dual_iff
#print axioms pointed_dual_iff_scalar

-- Corollary 4.3 and Theorem 4.5. Section, crossed product and based ring.
#print axioms normalizerQuotient
#print axioms Admissible.extension
#print axioms ExtensionH2.factor_cocycle
#print axioms ExtensionH2.factor_change
#print axioms Admissible.dualGroup
#print axioms Admissible.dualGroupEquiv
#print axioms Admissible.labels
#print axioms Admissible.degree
#print axioms Admissible.dualCategorification
#print axioms Admissible.dualGrothendieckRing

-- Theorem 4.9. Ratio of the two triple products.
#print axioms Categorification.productBasis
#print axioms Categorification.productScalar
#print axioms Categorification.productScalar_spec
#print axioms Categorification.productScalar_cocycle
#print axioms Categorification.productScalar_equivalence
#print axioms Admissible.dualAssociator
#print axioms Admissible.dualAssociator_cocycle
#print axioms Admissible.dual_equivalence

-- Theorem 5.8 and the criterion for braided equivalence of the centers.
#print axioms morita_iff_dual_group
#print axioms centers_iff_dual_group

-- Section 4 in coset coordinates.
#print axioms Naidu.Section.κ
#print axioms Naidu.Section.factor
#print axioms Naidu.Data
#print axioms Naidu.Data.rescale
#print axioms Naidu.Data.normalized_rep
#print axioms Naidu.Data.scalar_gauge
#print axioms Naidu.Data.scalar_cocycle
#print axioms Naidu.Data.eta_relation
#print axioms Naidu.Data.tildeν_cocycle
#print axioms Naidu.Data.tildeν_product
#print axioms Naidu.Data.ν
#print axioms Naidu.Data.ρ
#print axioms Naidu.Data.zeta_formula
#print axioms Naidu.Data.factor_cocycle
#print axioms Naidu.Data.rho_mul
#print axioms Naidu.Data.varpi_eq
#print axioms Naidu.Data.varpi_gauge
#print axioms Naidu.Data.varpi_cocycle
#print axioms Naidu.Data.pairing
#print axioms Naidu.Data.coordinates
#print axioms Naidu.Data.coordinates_mul
#print axioms Naidu.Biset.data
#print axioms Naidu.prism_law
#print axioms Naidu.Section.correction_law
#print axioms Naidu.Fiber.gauge
#print axioms Naidu.Fiber.transport
#print axioms Naidu.Fiber.data
#print axioms Naidu.Fiber.pairing
#print axioms Naidu.Fiber.subgroup

-- Recover the fiber product cochain from the subgroup bimodules.
#print axioms Bimodule.projection_triple
#print axioms Bimodule.projection_generator
#print axioms Bimodule.projection_of_free
#print axioms Categorification.productScalar_inv
#print axioms Naidu.scalar_relation
#print axioms Naidu.Generators.fiber
#print axioms GroupTheoreticalCategory.projection_isIso
#print axioms GroupTheoreticalCategory.product_ne_zero
#print axioms GroupTheoreticalCategory.product_scalar
#print axioms Admissible.product_assoc
#print axioms Admissible.projection
#print axioms Admissible.support
#print axioms Admissible.generators
#print axioms Admissible.fiber

-- Theorems 4.5 and 4.9 in coset coordinates for normalized input.
#print axioms GroupTheoreticalCategory.character_actions
#print axioms GroupTheoreticalCategory.coordinate_product
#print axioms Admissible.product_comparison
#print axioms Admissible.commutator
#print axioms Admissible.stabilizer_product
#print axioms Admissible.cosetData
#print axioms Admissible.pairing_character
#print axioms Admissible.pairing_bijective
#print axioms Admissible.coset_restriction
#print axioms Admissible.cosetLabels
#print axioms Admissible.cosetLabels_mul
#print axioms Admissible.coset_class
#print axioms Admissible.coset_equivalence

-- Theorem 5.8 and Corollary 5.9 using only groups and cochains.
#print axioms Naidu.Section.extend_primitive
#print axioms Naidu.Data.changeModule
#print axioms Naidu.Input
#print axioms Naidu.Input.multiply
#print axioms Naidu.Input.varpi
#print axioms Naidu.Input.Presents
#print axioms Naidu.Data.realize_eta
#print axioms Naidu.Data.realize
#print axioms Naidu.Data.recognition
#print axioms Naidu.Input.conjugation
#print axioms Naidu.Criterion
#print axioms SubgroupDatum.input_admissible
#print axioms SubgroupDatum.input_recognition
#print axioms morita_iff_coset
#print axioms centers_iff_coset
#print axioms doubles_iff_coset
#print axioms groups_iff_coset
