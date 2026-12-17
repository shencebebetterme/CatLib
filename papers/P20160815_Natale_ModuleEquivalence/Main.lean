/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:34:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ConjugateAlgebra

/-! # On the Equivalence of Module Categories over a Group-Theoretical Fusion Category

Sonia Natale, [arXiv:1608.04435v3](https://arxiv.org/abs/1608.04435v3).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Theorem 1.1. Derive the correction to the naive conjugacy test.
#check conjugationCochain
#check conjugationCochain_gauge
#check conjugationCochain_subgroup
#check SubgroupDatum.left_assoc
#check SubgroupDatum.middle_assoc
#check SubgroupDatum.right_assoc
#check SubgroupDatum.left_ne_zero
#check SubgroupDatum.right_ne_zero
#check SubgroupDatum.slide
#check translation_scalars
#check ScalarMatch
#check Matches.scalar
#check SubgroupDatum.translated_cochain
#check matches_iff_scalar
#check equivalent_iff_scalar
#check GroupTheoreticalCategory.moduleParameters
#check moduleParameters_eq_iff

-- Theorem 1.2. Conjugacy of the two algebra objects.
#check SubgroupDatum.translated
#check translated_group
#check subgroup_of_iso
#check GradedVec.SubgroupAlgebra.iso_iff_rescaling
#check scalar_iff_iso
#check equivalent_iff_conjugate_algebra
