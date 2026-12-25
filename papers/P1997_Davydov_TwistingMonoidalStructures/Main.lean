/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.FiniteHoms
public import CatLib.CategoryTheory.Abelian.Endomorphisms.IntegerAction
public import CatLib.FusionCategory.Deformation.FunctorInfinitesimal
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator

/-! # Twisting of monoidal structures

A. A. Davydov (1997). [Source](https://arxiv.org/abs/q-alg/9703001v1)

Evaluate natural endomorphisms at a generator and compare first-order twists with cohomology.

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
