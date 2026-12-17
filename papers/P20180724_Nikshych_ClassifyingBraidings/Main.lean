/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:49:09 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransverseSimples

/-! # Classifying braidings on fusion categories

Dmitri Nikshych, [arXiv:1801.06125v2](https://arxiv.org/abs/1801.06125v2).
-/

open CatLib.FusionCenter

-- Definition 3.1 and Theorem 3.2.
#check Transversal
#check transversal_iff_simple
#check fullOn_iff
#check fullOn_iff_finrank
#check transversal_iff_fullOn
#check braidingImage_iff
#check braidingImage_injective
#check IsBraidingSection.unique
#check IsBraidingSection.braiding
#check IsBraidingSection.image_eq
#check forget_equivalence
#check braidingSection
#check imageSubcategory_property
#check braidingEquiv
