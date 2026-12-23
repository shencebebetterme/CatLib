/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:34:37 +08:00
-/
import CatLib.FusionCategory.Pointed.ConjugateAlgebra
import CatLib.FusionCategory.Pointed.FiberScalarExample

/-! # On the Equivalence of Module Categories over a Group-Theoretical Fusion Category

Sonia Natale, [arXiv:1608.04435v3](https://arxiv.org/abs/1608.04435v3).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Theorem 1.1. Derive the correction to the naive conjugacy test.
#print axioms conjugationCochain
#print axioms conjugationCochain_gauge
#print axioms conjugationCochain_subgroup
#print axioms SubgroupDatum.left_assoc
#print axioms SubgroupDatum.middle_assoc
#print axioms SubgroupDatum.right_assoc
#print axioms SubgroupDatum.left_ne_zero
#print axioms SubgroupDatum.right_ne_zero
#print axioms SubgroupDatum.slide
#print axioms translation_scalars
#print axioms ScalarMatch
#print axioms Matches.scalar
#print axioms SubgroupDatum.translated_cochain
#print axioms matches_iff_scalar
#print axioms equivalent_iff_scalar
#print axioms GroupTheoreticalCategory.moduleParameters
#print axioms moduleParameters_eq_iff

-- Theorem 1.2. Conjugacy of the two algebra objects.
#print axioms SubgroupDatum.translated
#print axioms translated_group
#print axioms subgroup_of_iso
#print axioms GradedVec.SubgroupAlgebra.iso_iff_rescaling
#print axioms scalar_iff_iso
#print axioms equivalent_iff_conjugate_algebra

-- Lemmas 3.3 and 3.5, the projective action and its scalar correction.
#print axioms Natale.inverseScalar
#print axioms Natale.printedScalar
#print axioms Natale.fractions
#print axioms Natale.fractions_eq
#print axioms Natale.multiplier
#print axioms Natale.printed
#print axioms Natale.printed_eq
#print axioms SubgroupDatum.stabilizer
#print axioms SubgroupDatum.translate
#print axioms SubgroupDatum.scalar
#print axioms SubgroupDatum.scalar_cocycle
#print axioms SubgroupDatum.printed_comparison
#print axioms SubgroupDatum.printed_cocycle
#print axioms SubgroupDatum.leftEquiv
#print axioms SubgroupDatum.rightEquiv
#print axioms SubgroupDatum.operator
#print axioms SubgroupDatum.operator_spec
#print axioms SubgroupDatum.operator_mul
#print axioms SubgroupDatum.rescaled_mul
#print axioms Natale.Cyclic.cocycle
#print axioms Natale.Cyclic.normalized
#print axioms Natale.Cyclic.direct
#print axioms Natale.Cyclic.printed_value
#print axioms Natale.Cyclic.printed_failure
#print axioms Natale.Cyclic.sign_failure
