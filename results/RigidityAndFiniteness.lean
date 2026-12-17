/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 04:03:07 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.Ocneanu
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.Dimension.Cauchy
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.FusionCategory.Finiteness.PointedFunctors
public import CatLib.FusionCategory.Finiteness.Transformations
public import CatLib.FusionCategory.Finiteness.ModularTwists
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral

/-! # Rigidity, divisibility and finiteness of fusion categories -/

open CatLib

-- The relative central resolution for `F` has terms `Q ⊗ I(𝟙) ⊗ ⋯ ⊗ I(𝟙)`.
-- After forgetting to the target category it splits in any characteristic.
#check Cobar.complex
#check Cobar.Splitting.contract
#check IsInjectiveRelativeTo
#check DavydovYetter.coinducedUnit
#check DavydovYetter.forgetSplitting
#check DavydovYetter.injective_term
#check DavydovYetter.withCoefficients
#check DavydovYetter.cohomology

-- In characteristic zero the contraction lifts to the relative center,
-- producing primitives and `Hⁿ_DY(F,P,Q) = 0` for every `n > 0`.
#check DavydovYetter.contraction
#check DavydovYetter.exists_primitive
#check DavydovYetter.ocneanu_withCoefficients
#check DavydovYetter.ocneanu
#check ocneanuRigidity

-- A fully faithful tensor functor has algebraic integer index.
-- For a proper fusion subcategory `D ⊂ C` the index is at least two.
#check ClosedSimpleClasses.fpIndex
#check ClosedSimpleClasses.indexObject
#check ClosedSimpleClasses.fpDim_indexObject
#check ClosedSimpleClasses.two_le_fpIndex
#check categoricalLagrange

-- For spherical `C` over `ℂ`, `dim(C)` and `FSexp(C)` have the same prime support.
#check sphericalDimensionInteger
#check frobeniusSchurExponent
#check regularIndicator_reduction
#check regularIndicator_isUnit
#check categoricalCauchy_reduction
#check categoricalCauchy
#check categoricalCauchy_cyclotomic

-- The simple multiplicities bound the underlying functors. Between two
-- fixed functors, distinct monoidal transformations are linearly independent.
#check tensorFunctorMultiplicities
#check finite_underlying_tensorFunctors
#check linearIndependent_monoidalTransformations
#check finite_monoidalTransformations
#check card_monoidalTransformations_le

-- For pointed sources one can also count the monoidal structures up to
-- isomorphism. For fixed `G` the pointed tensor models are indexed by `H³(G,kˣ)`.
#check finite_associator_cohomology
#check finite_pointed_categorifications
#check exists_torsion_tensorDefect
#check finite_tensorFunctors_of_pointed
#check finite_of_pairwise_tensorFunctors_of_pointed

-- On any fixed fusion category, the lifts of simples to `Z(C)` bound the
-- braidings. Enumerating the group laws gives pointed ribbon rank-finiteness.
#check finite_halfBraidings
#check finite_braidings
#check finite_tensorIdentityAut
#check finite_ribbonStructures
#check RibbonStructure.pullback
#check PointedRank.finite_pointed_ribbon_of_rank

-- All complex modular categories of rank n have twists in one finite set.
-- Weak integrality also gives a uniform bound on the entire fusion table.
#check ribbonTwistLevel_dvd_rankBound
#check modularTwistVectors_finite
#check twistVector_mem
#check FusionCenter.modular_codegree_isIntegral
#check weaklyIntegral_modular_dimension_bound
#check boundedFusionTables_finite
#check weaklyIntegral_modular_table_mem
