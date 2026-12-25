/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.GaugeCounterexample
public import CatLib.Algebra.Cosimplicial.Range
public import CatLib.CategoryTheory.Abelian.Endomorphisms.FiniteHoms
public import CatLib.CategoryTheory.Abelian.Endomorphisms.IntegerAction
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Intervals
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Linked
public import CatLib.CategoryTheory.Monoidal.Twisting.TwistedUnit
public import CatLib.FusionCategory.Deformation.FunctorInfinitesimal
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator

/-! # Twisting of monoidal structures

A. A. Davydov (1997). [Source](https://arxiv.org/abs/q-alg/9703001v1)

Evaluate at a generator, identify tensor and associator twists, construct the cosimplicial algebra in all degrees and determine when gauge preserves cocycles.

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

-- §4. The cosimplicial algebra and group, with all cofaces and codegeneracies.
#check TensorNerve.Diagram
#check TensorNerve.Diagram.restrict_comp
#check TensorNerve.Diagram.image_restrict
#check TensorNerve.Diagram.extend
#check TensorNerve.Diagram.extend_natural
#check TensorNerve.Diagram.extend_extend
#check TensorNerve.Diagram.adjacent
#check TensorNerve.act
#check TensorNerve.act_comp
#check TensorNerve.actAlg
#check TensorNerve.automorphisms
#check TensorNerve.endomorphisms
#check TensorNerve.coface_apply
#check TensorNerve.codegeneracy_apply

-- Recover ordinary left-associated powers on tuples of arbitrary length.
#check TensorNerve.cons
#check TensorNerve.join
#check TensorNerve.step
#check TensorNerve.tuples
#check TensorNerve.power
#check TensorNerve.power_three
#check TensorNerve.powerIso
#check TensorNerve.powerGroup
#check TensorNerve.powerAlgebra
#check TensorNerve.endPower
#check TensorNerve.autPower
#check TensorNerve.powerGroup_toEnd
#check TensorNerve.blocks_entry
#check TensorNerve.powerAlgebra_apply

-- Linking for arbitrary monoidal functors and for the identity.
#check TensorNerve.act_commute
#check TensorNerve.Gap.hom
#check TensorNerve.act_gap_commute
#check TensorNerve.act_one
#check TensorNerve.act_two
#check TensorNerve.one_commutative
#check TensorNerve.two_commutative
#check TensorNerve.group_one_commutative
#check TensorNerve.group_two_commutative

-- §4, Proposition 2. Linking, subgroups and equivalences in all degrees.
#check Cosimplicial.Linked
#check Cosimplicial.linked_one_iff
#check Cosimplicial.CommutativeTo
#check Cosimplicial.GroupCommutativeTo
#check Cosimplicial.CommutativeTo.units
#check Cosimplicial.Cycle
#check Cosimplicial.Related
#check Cosimplicial.cycle_two_iff
#check Cosimplicial.cycle_three_iff
#check Cosimplicial.GroupCommutativeTo.mixed
#check Cosimplicial.linked_of_length
#check Cosimplicial.linked_gap
#check Cosimplicial.below_commute
#check Cosimplicial.linked_parity
#check Cosimplicial.face_commute
#check Cosimplicial.product_mul
#check Cosimplicial.cycles
#check Cosimplicial.mem_cycles
#check Cosimplicial.related_equivalence
#check Cosimplicial.Gauge
#check Cosimplicial.gauge_equivalence

-- The action with compatible orders and its orbit set, including degree n+1.
#check Cosimplicial.gauge_one
#check Cosimplicial.gauge_two
#check Cosimplicial.gauge_three
#check Cosimplicial.linked_of_skip
#check Cosimplicial.alternating_alternating
#check Cosimplicial.central_faces
#check Cosimplicial.differential_val
#check Cosimplicial.cycle_boundary
#check Cosimplicial.gauge_cycle
#check Cosimplicial.related_cycle
#check Cosimplicial.cycleAction
#check Cosimplicial.Cohomology
#check Cosimplicial.classOf_eq
#check Cosimplicial.classOf_eq_iff_orbit

-- The group quotient through degree n and its functoriality.
#check Cosimplicial.boundary_central
#check Cosimplicial.CohomologyGroup
#check Cosimplicial.groupEquiv
#check Cosimplicial.quotient_eq
#check Cosimplicial.classMap_one
#check Cosimplicial.classMap_comp
#check Cosimplicial.groupMap_eq

-- §4, Proposition 2(3). A three-element monoid and the printed gauge equation.
#check Cosimplicial.Words.one_commutative
#check Cosimplicial.Obstruction.square_zero
#check Cosimplicial.Obstruction.related
#check Cosimplicial.Obstruction.project_moved
#check Cosimplicial.Obstruction.defect
#check Cosimplicial.Obstruction.counterexample

-- The exact range of the printed assertion, over each nonzero coefficient ring.
#check Cosimplicial.map_cycle_iff
#check Cosimplicial.map_related
#check Cosimplicial.linearize
#check Cosimplicial.basisUnits_injective
#check Cosimplicial.Marked.commutative
#check Cosimplicial.Marked.zero
#check Cosimplicial.Marked.one
#check Cosimplicial.Marked.two
#check Cosimplicial.Marked.fail_zero
#check Cosimplicial.Marked.fail_one
#check Cosimplicial.Marked.fail_two
#check Cosimplicial.Marked.obstruction
#check Cosimplicial.preserves_iff
