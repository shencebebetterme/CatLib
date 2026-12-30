/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.FieldKernel
public import CatLib.FusionCategory.Fermionic.WeakGeneration
public import CatLib.FusionCategory.SuperWitt.RelativeProduct
public import CatLib.FusionCategory.SuperWitt.Simple.CompleteFactors
public import CatLib.FusionCategory.SuperWitt.Simple.UnitaryFactors
public import CatLib.FusionCategory.SuperWitt.Stabilization

/-! # On the structure of the Witt group of braided fusion categories

Alexei Davydov, Dmitri Nikshych and Victor Ostrik (2011). [Source](https://arxiv.org/abs/1109.5558v1)

Decompose slightly degenerate categories with no nontrivial Tannakian
subcategory over ℂ. Compare super-Witt representatives, then construct
the homomorphism by adjoining sVec and identify its kernel.

[Paper 21 · scope and proofs](../../docs/papers/Morita.md#p21)
-/

open CatLib

-- Theorem 4.13 over ℂ, attributed in the paper to V. Drinfeld.
-- Assume no nontrivial Tannakian subcategory. The relative product
-- applies to subcategories containing the transparent fermion.
#check SuperWitt.SSimple
#check SuperWitt.split
#check SuperWitt.Product.relativeProduct
#check SuperWitt.generates_iff
#check SuperWitt.factorOrder
#check SuperWitt.decomposition_inside
#check SuperWitt.decomposition

-- For an arbitrary subcategory S, first adjoin the symmetric center E.
-- Intersect each factor of S ⊔ E with S. These intersections give
-- ordinary Deligne factors if S omits E. The coordinates of all
-- subcategories together include the compatibility condition on splits.
#check SuperWitt.meet_inherited
#check SuperWitt.decomposition_unique
#check SuperWitt.restricted_factor_iff
#check SuperWitt.ordinarySplit
#check SuperWitt.ordinary_decomposition
#check SuperWitt.Model.saturationEquivalence
#check SuperWitt.ordinary_baseChange
#check SuperWitt.fullFactorOrder
#check SuperWitt.fullFactorOrder_centralizer

-- Equality in the super-Witt group can be checked on stabilizations,
-- complementary embeddings, or two maximal local condensations.
#check SuperWitt.class_eq_iff_stablyEquivalent
#check SuperWitt.class_eq_iff_commonRelativeCenter
#check SuperWitt.class_eq_iff_local
#check SuperWitt.class_eq_iff_braided

-- Proposition 5.13. Passing to `C ⊠ sVec` is additive on Witt classes.
-- Minimal extensions determine the image and give classes in the kernel.
#check SuperWitt.baseChange
#check SuperWitt.baseChange_classOf
#check SuperWitt.baseChange_of_minimalExtension
#check SuperWitt.baseChange_eq_zero_of_fpDim_four

-- Proposition 5.14 over ℂ, followed by the quotient and the description of each fiber.
#check Fermionic.isingSubgroup_eq
#check Fermionic.kernel_eq_isingSubgroup
#check SuperWitt.isingEquiv_one
#check SuperWitt.quotientEquiv_mk
#check SuperWitt.baseChange_eq_iff
#check SuperWitt.baseChange_eq_classOf_iff

-- Extensions of the complex results to algebraically closed fields of
-- characteristic zero.
#check SuperWitt.Model.exists_minimalExtension_over
#check SuperWitt.baseChange_surjective_over
#check SuperWitt.kernel_eq_isingSubgroup
#check SuperWitt.baseChange_eq_classOf_iff_over
#check SuperWitt.quotientEquivOver

-- Further consequences over ℂ. Test a class after maximal condensation.
#check SuperWitt.mem_pseudoUnitary_iff_local_factors
#check SuperWitt.mem_unitarizable_iff_local_factors
#check SuperWitt.unitarizableSubgroup_eq_iff_ssimple
