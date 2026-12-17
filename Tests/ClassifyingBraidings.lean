/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:49:11 +08:00
-/
import CatLib.FusionCategory.Center.TransverseSimples

/-! # Classifying braidings on fusion categories

Dmitri Nikshych, [arXiv:1801.06125v2](https://arxiv.org/abs/1801.06125v2).
-/

open CatLib.FusionCenter

-- Definition 3.1 and Theorem 3.2.
#print axioms Transversal
#print axioms transversal_iff_simple
#print axioms fullOn_iff
#print axioms fullOn_iff_finrank
#print axioms transversal_iff_fullOn
#print axioms braidingImage_iff
#print axioms braidingImage_injective
#print axioms IsBraidingSection.unique
#print axioms IsBraidingSection.braiding
#print axioms IsBraidingSection.image_eq
#print axioms forget_equivalence
#print axioms braidingSection
#print axioms imageSubcategory_property
#print axioms braidingEquiv
