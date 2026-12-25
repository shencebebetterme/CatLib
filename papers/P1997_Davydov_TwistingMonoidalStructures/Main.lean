/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.FiniteHoms
public import CatLib.CategoryTheory.Abelian.Endomorphisms.IntegerAction
public import CatLib.CategoryTheory.Monoidal.Twisting.TwistedUnit
public import CatLib.FusionCategory.Deformation.FunctorInfinitesimal
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator

/-! # Twisting of monoidal structures

A. A. Davydov (1997). [Source](https://arxiv.org/abs/q-alg/9703001v1)

Evaluate endomorphisms at a generator, identify tensor and associator twists with nonabelian cocycles, and compare infinitesimal deformations with cohomology.

[Paper 38 · scope and proofs](../../docs/papers/Fusion.md#p38)
-/

open CatLib CatLib.DavydovYetter

-- §2. Tensoring with all ground modules.
#check Copower.presented
#check Copower.System.action
#check Copower.standard
#check Copower.adjunction
#check Copower.comparison_isIso
#check Copower.leftLinear
#check Copower.module_transformation

-- Proposition 1. Projective generators and finite presentations in either direction.
#check Endomorphisms.evaluation
#check Endomorphisms.mem_commutant
#check Endomorphisms.evaluation_bijective_iff
#check Endomorphisms.separatorEquiv
#check Endomorphisms.coseparatorEquiv
#check Endomorphisms.finiteEquiv
#check Endomorphisms.cofiniteEquiv
#check Endomorphisms.extension_iff
#check Endomorphisms.coextension_iff
#check Endomorphisms.extends_regular
#check Endomorphisms.isIso_of_regular
#check Endomorphisms.free_entry_induction
#check Endomorphisms.projective_extension
#check Endomorphisms.projectiveEquiv
#check Endomorphisms.generatorEquiv
#check Endomorphisms.generatorEquiv_apply

-- The cofree extension test and its finite projective case.
#check Endomorphisms.cofree_entry_iff
#check Endomorphisms.injective_extension
#check Endomorphisms.detects_of_projective
#check Endomorphisms.finiteCoefficientEquiv
#check Endomorphisms.cogeneratorEquiv

-- Proposition 1, cofree assertion. A monic unit does not suffice over the integers.
#check CommaExact.abelian
#check Endomorphisms.Gluing.adjunction
#check Endomorphisms.Gluing.cofree_preserves_all
#check Endomorphisms.Gluing.projection_commutes
#check Endomorphisms.Gluing.projection_no_extension
#check Endomorphisms.IntegerArrow.no_functionals
#check Endomorphisms.IntegerArrow.hypotheses
#check Endomorphisms.IntegerArrow.counterexample
#check Endomorphisms.IntegerArrow.injective
#check Endomorphisms.IntegerArrow.forgetLinear
#check Endomorphisms.IntegerArrow.rightLinear
#check Endomorphisms.IntegerArrow.leftLinear
#check Endomorphisms.IntegerArrow.module_counterexample
#check Endomorphisms.IntegerArrow.not_coseparator

-- Proposition 4, degrees two and three, for gauges reducing to the identity.
#check TensorDeformation.classEquiv
#check AssociatorDeformation.classEquiv

-- §§3–4. Tensorator coordinates and first and second cocycles without a unit.
#check Twisting.gaugeAction
#check Twisting.gauge_equivalence
#check Twisting.coordinates
#check Twisting.diff_mul
#check Twisting.tensorDiff_injective
#check Twisting.tensorDiff_mul
#check Twisting.ends_commute
#check Twisting.mem_oneCycles
#check Twisting.oneCycles_iff
#check Twisting.face20_hom
#check Twisting.face21_hom
#check Twisting.face22_hom
#check Twisting.face23_hom
#check Twisting.twoCycle_iff
#check Twisting.tensoratorEquiv
#check Twisting.tensoratorEquiv_apply
#check Twisting.transport
#check Twisting.tensor_gauge_iff
#check Twisting.twoCycle_gauge
#check Twisting.hTwoEquiv

-- Recover full strong monoidal structures on unital categories.
#check Twisting.comparisonEquiv
#check Twisting.oneCycles_iff_monoidal
#check Twisting.monoidalEquiv
#check Twisting.unitalSetoid_iff
#check Twisting.unitalEquiv

-- §§3–4. Group law on h²(id), including the linear case.
#check Twisting.odd_commute
#check Twisting.even_commute
#check Twisting.outside_central
#check Twisting.merge_central
#check Twisting.mem_twoCycles
#check Twisting.classOf_eq
#check Twisting.classOf_mul
#check Twisting.second_eq
#check Twisting.second_comp
#check Twisting.second_identity
#check Twisting.ProductAut.of_mul
#check Twisting.Strong.counit
#check Twisting.TensorAut.forget
#check Twisting.TensorAut.mem_ker
#check Twisting.TensorAut.kernelEquiv
#check Twisting.TensorAut.kernelEquiv_second
#check Twisting.mem_linearAut
#check Twisting.mem_linearTensorAut
#check Twisting.linearKernelEquiv

-- §§3–4. The pentagon, ternary cocycles, and the two relations on associators.
#check Twisting.pentagon_iff
#check Twisting.longPath_diff
#check Twisting.shortPath_diff
#check Twisting.associatorDiff_mul
#check Twisting.associatorDiff_injective
#check Twisting.threeCycle_iff
#check Twisting.threeCycle_inv_iff
#check Twisting.associatorEquiv
#check Twisting.pullAssociator_unique
#check Twisting.pullStructure_comparison
#check Twisting.associator_gauge_iff
#check Twisting.related_iff
#check Twisting.threeCycle_gauge
#check Twisting.hThreeEquiv
#check Twisting.Forms.carries_push
#check Twisting.Forms.smul_eq_iff
#check Twisting.Forms.stabilizer_eq_range
#check Twisting.Forms.equivalentBy_iff
#check Twisting.Forms.orbitEquiv
#check Twisting.Forms.equivalentBy_top
#check Twisting.Forms.equivalentBy_linear
#check Twisting.twistedUnit_unique
#check Twisting.related_iff_unital
#check Twisting.ofThreeCycle
#check Twisting.ofThreeCycle_hom
