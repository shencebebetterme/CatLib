/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.FreeContraction
public import CatLib.CategoryTheory.Homological.Bar.HochschildCounterexample
public import CatLib.CategoryTheory.Homological.Bar.HochschildLow
public import CatLib.CategoryTheory.Homological.Bar.IntegerEnvelope
public import CatLib.CategoryTheory.Homological.Bar.SplitCoefficients
public import CatLib.CategoryTheory.Homological.Relative.AugmentedScalars
public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.FusionCategory.Rigidity.Ocneanu
public import CatLib.TensorCategory.Center.RelativeRigidRight
public import CatLib.TensorCategory.DavydovYetter.ActionComponents
public import CatLib.TensorCategory.DavydovYetter.CoendDifferential
public import CatLib.TensorCategory.DavydovYetter.DinaturalFaces
public import CatLib.TensorCategory.DavydovYetter.FiniteAdjunction
public import CatLib.TensorCategory.DavydovYetter.Hopf.CoregularFormula
public import CatLib.TensorCategory.DavydovYetter.Hopf.HochschildDY
public import CatLib.TensorCategory.DavydovYetter.Hopf.Inclusion
public import CatLib.TensorCategory.DavydovYetter.Hopf.InducedTensor
public import CatLib.TensorCategory.DavydovYetter.Hopf.ModuleIsomorphism
public import CatLib.TensorCategory.DavydovYetter.Hopf.Resolution
public import CatLib.TensorCategory.DavydovYetter.InnerDerivation
public import CatLib.TensorCategory.DavydovYetter.PositiveCharacteristic

/-! # Davydov–Yetter cohomology, comonads and Ocneanu rigidity

Azat M. Gainutdinov, Jonas Haferkamp and Christoph Schweigert (2019). [Source](https://arxiv.org/abs/1910.06094v2)

Identify Davydov–Yetter cohomology with comonad cohomology, prove multifusion rigidity and compute the bar models for Hopf algebras and their forgetful functors.

[Paper 34 · scope and proofs](../../docs/papers/Fusion.md#p34)
-/

open CatLib CatLib.DavydovYetter

-- §§2.1–2.2. Relative projectives, the standard complex and its comparison maps.
#check CatLib.Bar.split_free
#check CatLib.Bar.split_iff_retract
#check CatLib.Bar.split_of_projective
#check CatLib.Bar.d_comp_d
#check CatLib.Bar.fill
#check CatLib.Bar.comonadResolves
#check CatLib.Bar.freeHomotopy_contract
#check Augmented.ExactFor.exists_map
#check Augmented.ExactFor.homotopic
#check Augmented.ComonadResolves.homotopyEquiv
#check Augmented.ComonadResolves.homologyIso
#check Augmented.ComonadResolves.cohomologyIso
#check CatLib.Bar.homologyFunctor
#check CatLib.Bar.cohomologyFunctor
#check CatLib.Bar.homologyComparison
#check CatLib.Bar.cohomologyComparison
#check CatLib.Bar.contract_section
#check CatLib.Bar.homology_isZero
#check CatLib.Bar.cohomology_isZero
#check Augmented.ComonadResolves.representableEquiv

-- Proposition 2.14. Monad modules and the order of the faces in (2.23).
#check CatLib.Bar.changeComonad
#check CatLib.Bar.compositeResolves
#check CatLib.Bar.compositeEquiv
#check CatLib.Bar.algebraIso
#check MonadBar.nonhomogeneousD_apply
#check MonadBar.nonhomogeneousIso

-- Example 2.11. Relative and ordinary cohomology over a commutative ground ring.
#check InternalHochschild.barResolves
#check InternalHochschild.comonadEquiv
#check ScalarExtension.adjunction
#check ScalarExtension.projective_iff
#check ScalarExtension.relative_iff
#check ScalarExtension.all_projectives_iff
#check ScalarExtension.IntegerEnvelope.counterexample
#check Enveloping.equivalence
#check Enveloping.iterated
#check Enveloping.relativeEquiv
#check Enveloping.ordinaryEquiv
#check Enveloping.comparison
#check Enveloping.ordinaryEquiv_apply
#check Enveloping.zeroEquiv
#check Enveloping.oneEquiv
#check Enveloping.two_injective
#check Enveloping.two_mem_iff

-- The comparison can fail to be onto in degree two.
#check CatLib.Bar.torsion_ext_two
#check Enveloping.SquareZero.witness_ne_zero
#check Enveloping.SquareZero.hochschild_vanishing
#check Enveloping.SquareZero.counterexample

-- Remark 3.7. Degree zero and derivations modulo inner derivations.
#check DavydovYetter.Bar.degreeZero_d
#check DavydovYetter.Bar.zeroEquiv
#check DavydovYetter.Bar.zeroEquiv_apply
#check DavydovYetter.Bar.naturalOne_closed_iff
#check DavydovYetter.Bar.inner_d
#check DavydovYetter.Bar.mem_innerDerivations
#check DavydovYetter.Bar.derivationClass_ker
#check DavydovYetter.Bar.derivationQuotientEquiv
#check DavydovYetter.Bar.derivationQuotientEquiv_mk

-- Proposition 3.10 and equations (3.23)–(3.24).
#check DavydovYetter.Bar.ofCoends
#check HopfDouble.Relative.centralIso
#check HopfDouble.Relative.centralIso_over
#check HopfDouble.Relative.centralIso_inverse_over
#check HopfDouble.Relative.centralIso_strict
#check HopfDouble.Relative.centralIso_inverse_strict
#check HopfDouble.Relative.centralIso_action
#check HopfDouble.Relative.centralIso_crossing

-- Theorem 3.11 and Corollary 3.12. Comparison in every degree and both coefficients.
#check DavydovYetter.Bar.read_zero
#check DavydovYetter.Bar.read_head
#check DavydovYetter.Bar.read_d
#check DavydovYetter.Bar.d_apply
#check DavydovYetter.Bar.complex_eq
#check DavydovYetter.Bar.comparisonIso
#check DavydovYetter.Bar.cohomologyEquiv
#check DavydovYetter.Bar.module_action
#check DavydovYetter.Bar.moduleComparisonIso
#check DavydovYetter.Bar.naturalComparison
#check DavydovYetter.Bar.cohomologyFunctor
#check DavydovYetter.Bar.coefficient_maps
#check DavydovYetter.Bar.iteratedCoendEquiv
#check DavydovYetter.Bar.coend_differential

-- Lemma 3.17, Corollary 3.18 and Remark 3.19. Multifusion sources.
#check DavydovYetter.Bar.multifusion_center
#check DavydovYetter.Bar.multifusion_central_modules
#check DavydovYetter.Bar.ocneanu
#check DavydovYetter.Bar.exists_primitive
#check DavydovYetter.Bar.multifusion_of_dimension_ne_zero
#check DavydovYetter.Bar.ocneanu_of_dimension_ne_zero

-- The fusion-source cobar argument.
#check RelativeCenter.rightRigidCategory
#check exists_primitive
#check Multilinear.ocneanu

-- Equations (3.14)–(3.17). The coend over the full product category.
#check DavydovYetter.Bar.Inputs.Tuple
#check DavydovYetter.Bar.Inputs.functor
#check DavydovYetter.Bar.Inputs.natural_iff
#check DavydovYetter.Bar.Inputs.dinatural_iff
#check DavydovYetter.Bar.Inputs.bendEquiv
#check DavydovYetter.Bar.Inputs.inclusion_dinatural
#check DavydovYetter.Bar.Inputs.isColimit
#check DavydovYetter.Bar.Inputs.inclusion_comp
#check DavydovYetter.Bar.Inputs.inclusion_succ

-- Equations (3.19)–(3.24). Determining the structure maps on coend components.
#check DavydovYetter.Bar.Inputs.injection
#check DavydovYetter.Bar.Inputs.unit_formula
#check DavydovYetter.Bar.Inputs.injection_action
#check DavydovYetter.Bar.Inputs.crossing_injection
#check DavydovYetter.Bar.Inputs.injection_ext
#check DavydovYetter.Bar.Inputs.joint_ext
#check DavydovYetter.Bar.Inputs.joint_mul
#check DavydovYetter.Bar.Inputs.unique_multiplication
#check DavydovYetter.Bar.Inputs.counit_formula
#check DavydovYetter.Bar.Inputs.comultiplication_formula
#check DavydovYetter.Bar.Inputs.unique_counit
#check DavydovYetter.Bar.Inputs.unique_comultiplication
#check DavydovYetter.Bar.Inputs.unique_action
#check DavydovYetter.Bar.Inputs.unique_crossing
#check DavydovYetter.Bar.Inputs.inverse_crossing

-- Lemmas 3.13 and 3.15. Dinatural cochains, including the signs of (3.33) and (3.37).
#check DavydovYetter.Bar.Inputs.evaluate_reduceCochain
#check DavydovYetter.Bar.Inputs.separate_mate
#check DavydovYetter.Bar.Inputs.last_mate
#check DavydovYetter.Bar.Inputs.bend_prepend
#check DavydovYetter.Bar.Inputs.bend_boundary
#check DavydovYetter.Bar.Inputs.dinatD_formula
#check DavydovYetter.Bar.Inputs.dinatIso
#check DavydovYetter.Bar.Inputs.dinatIso_apply
#check DavydovYetter.Bar.Inputs.restrict_d_apply
#check DavydovYetter.Bar.Inputs.reducedIso
#check DavydovYetter.Bar.Inputs.reducedIso_apply

-- §4.1. The central monad, the double and the order of the differential.
#check DavydovYetter.Hopf.doubleSpace_tmul
#check DavydovYetter.Hopf.doubleCross
#check DavydovYetter.Hopf.doubleEquivalence
#check DavydovYetter.Hopf.double_action
#check DavydovYetter.Hopf.coadjointIso
#check DavydovYetter.Hopf.coadjoint_action
#check DavydovYetter.Hopf.coadjoint_unit
#check DavydovYetter.Hopf.coadjoint_map
#check DavydovYetter.Hopf.coadjoint_counit
#check DavydovYetter.Hopf.coadjoint_mul
#check DavydovYetter.Hopf.coadjoint_family
#check DavydovYetter.Hopf.coadjoint_trivial
#check DavydovYetter.Hopf.moduleAction_apply
#check DavydovYetter.Hopf.actionOfModule_unique
#check DavydovYetter.Hopf.centralModuleIso
#check DavydovYetter.Hopf.iteratedIso
#check DavydovYetter.Hopf.word_ext
#check DavydovYetter.Hopf.word_action
#check DavydovYetter.Hopf.differential_word
#check DavydovYetter.Hopf.doubleDYIso
#check CatLib.Bar.faceSign_mod
#check CatLib.Bar.faceIso_apply

-- Corollary 4.6 through Corollary 4.9. Resolution and relative projectives.
#check DavydovYetter.Hopf.double_resolves
#check DavydovYetter.Hopf.resolutionIso
#check DavydovYetter.Hopf.resolution_left
#check DavydovYetter.Hopf.resolution_word
#check DavydovYetter.Hopf.induction_balanced
#check DavydovYetter.Hopf.induceTensor_action
#check DavydovYetter.Hopf.inductionAdjunction
#check DavydovYetter.Hopf.relativeProjective_iff
#check DavydovYetter.Hopf.projective_dual

-- Adjunction for general monoidal functors, specializing to Theorem 4.11.
#check DavydovYetter.Bar.pushAdjunction
#check DavydovYetter.Bar.interchange
#check DavydovYetter.Bar.adjunctionIso
#check DavydovYetter.Bar.coregularIso
#check DavydovYetter.Bar.finiteCoregularIso

-- §4.3. The coregular coefficient, bar differentials and inclusions.
#check DavydovYetter.Hopf.coregular_counit
#check DavydovYetter.Hopf.coaction_convolution
#check DavydovYetter.Hopf.betaCoregular_apply
#check DavydovYetter.Hopf.coregularBarIso
#check DavydovYetter.Hopf.coregularIso
#check FiniteModuleRep.freeCochain_d
#check FiniteModuleRep.barHochschildIso
#check DavydovYetter.Hopf.hochschildModuleIso
#check DavydovYetter.Hopf.hochschildDYIso
#check DavydovYetter.Hopf.coregularDYIso
#check FiniteModuleRep.cofreeAdjunction_apply
#check DavydovYetter.Hopf.hochschildReducedIso
#check DavydovYetter.Hopf.coregular_d_apply
#check DavydovYetter.Bar.coregularInclusion_apply
#check DavydovYetter.Bar.fiberInclusion_injective
#check DavydovYetter.Hopf.inclusion_apply
#check DavydovYetter.Hopf.forgetCochains_injective
#check DavydovYetter.Hopf.forgetCohomology

-- Lemma 5.6. The splitting argument over an augmented algebra.
#check AugmentedScalars.hom_exact
