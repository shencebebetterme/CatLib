/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.GaugeCounterexample
public import CatLib.Algebra.Cosimplicial.Range
public import CatLib.Algebra.Cosimplicial.Tangent.Total
public import CatLib.CategoryTheory.Abelian.Endomorphisms.FiniteHoms
public import CatLib.CategoryTheory.Abelian.Endomorphisms.IntegerAction
public import CatLib.CategoryTheory.Linear.BimodulePowers.Amitsur
public import CatLib.CategoryTheory.Linear.BimodulePowers.Reverse
public import CatLib.CategoryTheory.Linear.ModuleObjects.AdjunctionExamples
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Gauge
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Move
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Components
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Counterexample
public import CatLib.CategoryTheory.Linear.ModuleObjects.Infinitesimal
public import CatLib.CategoryTheory.Linear.ModuleObjects.Polynomial
public import CatLib.CategoryTheory.Linear.ModuleObjects.PositiveCharacteristic
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Consecutive
public import CatLib.CategoryTheory.Monoidal.Twisting.TwistedUnit
public import CatLib.FusionCategory.Deformation.FunctorInfinitesimal
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator

/-! # Twisting of monoidal structures

A. A. Davydov (1997). [Source](https://arxiv.org/abs/q-alg/9703001v1)

Evaluate at a generator, recover twisting classes from all tensor powers, check gauge preservation, compute base change in every degree for commutative finite projective coefficients, compute the tangent fibre and its obstruction to linearity, identify the bimodule complex with centres and Amitsur cohomology in the commutative case, and recover the bar complex before and after twisting, regular Galois coalgebras and outer automorphism kernel for bialgebra modules.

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

-- §4. The actual cofaces in degrees one and two.
#check TensorNerve.Low.unary
#check TensorNerve.Low.binary
#check TensorNerve.Low.ternary
#check TensorNerve.Low.quaternary
#check TensorNerve.Low.twoIso
#check TensorNerve.Low.threeIso
#check TensorNerve.Low.fourIso
#check TensorNerve.Low.oneAut
#check TensorNerve.Low.twoAut
#check TensorNerve.Low.threeAut
#check TensorNerve.Low.fourAut
#check TensorNerve.Low.unary_zero
#check TensorNerve.Low.unary_one
#check TensorNerve.Low.unary_two
#check TensorNerve.Low.face10
#check TensorNerve.Low.face11
#check TensorNerve.Low.face12
#check TensorNerve.Low.cycle_one
#check TensorNerve.Low.binary_zero
#check TensorNerve.Low.binary_three
#check TensorNerve.Low.binary_one
#check TensorNerve.Low.binary_two
#check TensorNerve.Low.binary_face0
#check TensorNerve.Low.binary_face1
#check TensorNerve.Low.binary_face2
#check TensorNerve.Low.binary_face3
#check TensorNerve.Low.cycle_two
#check TensorNerve.Low.gauge_two_iff
#check TensorNerve.Low.secondEquiv
#check TensorNerve.Low.structuresEquiv
#check TensorNerve.Low.identityGroup
#check TensorNerve.Low.kernelEquiv
#check TensorNerve.Low.linearKernel

-- The five cofaces and the gauge equation for the associator.
#check TensorNerve.Low.mul4_first
#check TensorNerve.Low.mul4_middle_pair
#check TensorNerve.Low.mul4_last_pair
#check TensorNerve.Low.triple_spec
#check TensorNerve.Low.ternary_first
#check TensorNerve.Low.ternary_face0
#check TensorNerve.Low.ternary_face4
#check TensorNerve.Low.ternary_face1
#check TensorNerve.Low.ternary_face2
#check TensorNerve.Low.ternary_face3
#check TensorNerve.Low.cycle_three
#check TensorNerve.Low.gauge_three_iff
#check TensorNerve.Low.thirdEquiv
#check TensorNerve.Low.formsEquiv

-- Changes of universe between diagrams and tuples.
#check Cosimplicial.GroupIso
#check Cosimplicial.GroupIso.cycle_iff
#check Cosimplicial.GroupIso.gauge_iff
#check Cosimplicial.GroupIso.classes
#check Cosimplicial.GroupIso.quotient
#check TensorNerve.groupCoordinates
#check TensorNerve.unitsCoordinates
#check TensorNerve.diagramUnits
#check TensorNerve.Low.powerStructures
#check TensorNerve.Low.powerStructures_apply
#check TensorNerve.Low.powerKernel
#check TensorNerve.Low.powerForms

-- §5. Alternating cofaces and scalar extension to dual numbers.
#check Cosimplicial.Tangent.complex
#check Cosimplicial.Tangent.d_apply
#check Cosimplicial.Tangent.d_d
#check Cosimplicial.Tangent.H
#check Cosimplicial.Tangent.cls_eq
#check Cosimplicial.Tangent.d_eq
#check Cosimplicial.Tangent.dual
#check Cosimplicial.Tangent.extend
#check Cosimplicial.Tangent.extend_commutative
#check Cosimplicial.Tangent.reduce
#check Cosimplicial.Tangent.lift
#check Cosimplicial.Tangent.scale
#check Cosimplicial.Tangent.exp
#check Cosimplicial.Tangent.exp_add
#check Cosimplicial.Tangent.map_exp
#check Cosimplicial.Tangent.factor
#check Cosimplicial.Tangent.conjugate

-- Proposition 4 with a fixed trivialization after reduction.
#check Cosimplicial.Tangent.cycle_exp
#check Cosimplicial.Tangent.cocycleEquiv
#check Cosimplicial.Tangent.based_iff
#check Cosimplicial.Tangent.based_iff_printed
#check Cosimplicial.Tangent.tangentClass_eq
#check Cosimplicial.Tangent.Space
#check Cosimplicial.Tangent.linearEquiv
#check Cosimplicial.Tangent.linearEquiv_exp
#check Cosimplicial.Tangent.multiply_val
#check Cosimplicial.Tangent.of_add
#check Cosimplicial.Tangent.of_smul
#check TensorDeformation.classEquiv
#check AssociatorDeformation.classEquiv

-- The fibre without a chosen trivialization.
#check Cosimplicial.Tangent.Stabilizer
#check Cosimplicial.Tangent.act_by_lift
#check Cosimplicial.Tangent.onCycles
#check Cosimplicial.Tangent.adjoint_d
#check Cosimplicial.Tangent.residual
#check Cosimplicial.Tangent.residual_cls
#check Cosimplicial.Tangent.gauge_iff_orbit
#check Cosimplicial.Tangent.reduction
#check Cosimplicial.Tangent.Fibre
#check Cosimplicial.Tangent.compare_cls
#check Cosimplicial.Tangent.compare_surjective
#check Cosimplicial.Tangent.compare_eq
#check Cosimplicial.Tangent.fibreEquiv
#check Cosimplicial.Tangent.compare_bijective_iff
#check Cosimplicial.Tangent.residual_trivial
#check Cosimplicial.Tangent.fullEquiv

-- §5. The product on cochains and on cohomology.
#check Cosimplicial.Tangent.front
#check Cosimplicial.Tangent.back
#check Cosimplicial.Tangent.front_early
#check Cosimplicial.Tangent.back_late
#check Cosimplicial.Tangent.cup
#check Cosimplicial.Tangent.cup_assoc
#check Cosimplicial.Tangent.cup_one
#check Cosimplicial.Tangent.one_cup
#check Cosimplicial.Tangent.cup_early
#check Cosimplicial.Tangent.cup_late
#check Cosimplicial.Tangent.cup_meet
#check Cosimplicial.Tangent.leibniz
#check Cosimplicial.Tangent.cup_closed
#check Cosimplicial.Tangent.cupZ_left
#check Cosimplicial.Tangent.cupZ_right
#check Cosimplicial.Tangent.cupH
#check Cosimplicial.Tangent.cupH_cls
#check Cosimplicial.Tangent.cupH_assoc
#check Cosimplicial.Tangent.cupH_one
#check Cosimplicial.Tangent.one_cupH
#check Cosimplicial.Tangent.Homogeneous.total
#check Cosimplicial.Tangent.Homogeneous.inc_mul
#check Cosimplicial.Tangent.graded
#check Cosimplicial.Tangent.cohomology
#check Cosimplicial.Tangent.includeTerm_mul
#check Cosimplicial.Tangent.includeClass_mul
#check Cosimplicial.Tangent.totalD_square
#check Cosimplicial.Tangent.totalD_product

-- The Lie algebra of derivations and its quotient by the central boundaries.
#check Cosimplicial.Tangent.one_cycle_iff
#check Cosimplicial.Tangent.symmetrized
#check Cosimplicial.Tangent.skew
#check Cosimplicial.Tangent.commutator_closed
#check Cosimplicial.Tangent.boundary_central
#check Cosimplicial.Tangent.derivations
#check Cosimplicial.Tangent.project_surjective
#check Cosimplicial.Tangent.central_ideal
#check Cosimplicial.Tangent.lieEquiv
#check Cosimplicial.Tangent.project_lie
#check TensorNerve.Low.oneAlg
#check TensorNerve.Low.derivation_iff

-- §5. The cup is the tensor product on the original tuple.
#check TensorNerve.combine
#check TensorNerve.cup_hom
#check TensorNerve.dividePower
#check TensorNerve.cup_power_app
#check TensorNerve.part_blocks
#check TensorNerve.concatenate
#check TensorNerve.cup_tensor
#check Cosimplicial.Tangent.AlgebraIso
#check Cosimplicial.Tangent.AlgebraIso.differential
#check Cosimplicial.Tangent.AlgebraIso.product
#check Cosimplicial.Tangent.AlgebraIso.cohomology
#check Cosimplicial.Tangent.AlgebraIso.cohomology_cls
#check Cosimplicial.Tangent.AlgebraIso.cohomology_one
#check Cosimplicial.Tangent.AlgebraIso.cohomology_cup
#check TensorNerve.algebraCoordinates
#check TensorNerve.powerCohomology
#check TensorNerve.powerCohomology_cup

-- §5. Module objects, induction and coinduction with finite projective coefficients.
#check ModuleObjects
#check ModuleObjects.comm
#check ModuleObjects.forget
#check ModuleObjects.lift
#check ModuleObjects.lift_ρ
#check ModuleObjects.lift_forget
#check ModuleObjects.DualFamily
#check ModuleObjects.DualFamily.ofProjective
#check ModuleObjects.DualFamily.sum
#check ModuleObjects.DualFamily.projector
#check ModuleObjects.DualFamily.idempotent
#check ModuleObjects.DualFamily.obj
#check ModuleObjects.DualFamily.ι_desc
#check ModuleObjects.DualFamily.hom_ext
#check ModuleObjects.DualFamily.ι_π
#check ModuleObjects.DualFamily.image_resolution
#check ModuleObjects.DualFamily.map_ext
#check ModuleObjects.DualFamily.ι_left
#check ModuleObjects.DualFamily.free
#check ModuleObjects.DualFamily.ι_induce
#check ModuleObjects.DualFamily.freeHom
#check ModuleObjects.DualFamily.adjunction
#check ModuleObjects.DualFamily.dual
#check ModuleObjects.DualFamily.ι_ev
#check ModuleObjects.DualFamily.collect_ev
#check ModuleObjects.DualFamily.shift_ev
#check ModuleObjects.DualFamily.cofree
#check ModuleObjects.DualFamily.coinduce_ev
#check ModuleObjects.DualFamily.cofreeHom
#check ModuleObjects.DualFamily.coadjunction

-- When does the regular module give the right adjoint?
#check ModuleObjects.DualFamily.changeIso
#check ModuleObjects.DualFamily.ιEquiv
#check ModuleObjects.IsFrobenius
#check ModuleObjects.DualFamily.freeCofreeIso
#check ModuleObjects.DualFamily.right_of_frobenius
#check ModuleObjects.DualFamily.right_iff_frobenius
#check ModuleObjects.frobenius_iff_form
#check ModuleObjects.SquareZero.dual_frobenius
#check ModuleObjects.SquareZero.coordinates
#check ModuleObjects.SquareZero.not_frobenius
#check ModuleObjects.SquareZero.module_criterion
#check ModuleObjects.SquareZero.counterexample
#check ModuleObjects.SquareZero.dual_adjunction

-- §5, Proposition 3 in degree one. Compute the full centralizer.
#check ModuleObjects.extend
#check ModuleObjects.scalar_commute
#check ModuleObjects.baseChange
#check ModuleObjects.baseChange_app
#check ModuleObjects.scalarChange_app
#check ModuleObjects.representation
#check ModuleObjects.restrict_injective
#check ModuleObjects.DualFamily.entry_app
#check ModuleObjects.DualFamily.entry_ext
#check ModuleObjects.DualFamily.recover
#check ModuleObjects.DualFamily.recover_tmul
#check ModuleObjects.DualFamily.reconstruct
#check ModuleObjects.DualFamily.underlyingEquiv
#check ModuleObjects.equivariantEquiv
#check ModuleObjects.centralizer
#check ModuleObjects.fromCenter
#check ModuleObjects.rawEquiv_mem
#check ModuleObjects.centralizerEquiv
#check ModuleObjects.centralizerEquiv_apply
#check ModuleObjects.centralizer_criterion

-- Two hypotheses giving the base change isomorphism.
#check ModuleObjects.exact_test
#check ModuleObjects.test_tensor
#check ModuleObjects.fromCenter_bijective
#check ModuleObjects.flatEquiv
#check ModuleObjects.flatEquiv_apply
#check ModuleObjects.projectiveEquiv
#check ModuleObjects.projectiveEquiv_apply
#check ModuleObjects.commutative_baseChange
#check ModuleObjects.Dual.tensorEquiv
#check ModuleObjects.infinitesimalEquiv
#check ModuleObjects.infinitesimalEquiv_app

-- Commutative polynomial coefficients and a family of regular modules.
#check ModuleObjects.Families.hypotheses
#check ModuleObjects.Families.diagonal
#check ModuleObjects.Families.diagonal_value
#check ModuleObjects.Families.tmul_value
#check ModuleObjects.Families.finite_span
#check ModuleObjects.Families.finite_of_surjective
#check ModuleObjects.Families.missing
#check ModuleObjects.Families.counterexample

-- A test for each linear relation. This also proves necessity of flatness.
#check ModuleObjects.Relations.Test
#check ModuleObjects.Relations.coordinates
#check ModuleObjects.Relations.commutator_v
#check ModuleObjects.Relations.center_relation
#check ModuleObjects.Relations.element_mem
#check ModuleObjects.Relations.trivial_of_image
#check ModuleObjects.Relations.image_iff
#check ModuleObjects.Relations.trivial_of_surjective
#check ModuleObjects.flat_iff_tests
#check ModuleObjects.flat_iff_finite_free
#check ModuleObjects.flat_iff_projective
#check ModuleObjects.surjective_criterion
#check ModuleObjects.flat_iff_surjective
#check ModuleObjects.flat_iff_baseChange
#check ModuleObjects.Relations.torsion_obstruction
#check ModuleObjects.PositiveCharacteristic.hypotheses
#check ModuleObjects.PositiveCharacteristic.obstruction
#check ModuleObjects.PositiveCharacteristic.counterexample

-- §5. The balanced tensor product over a commutative finite projective algebra.
#check ModuleObjects.Balanced.q
#check ModuleObjects.Balanced.balance
#check ModuleObjects.Balanced.q_desc
#check ModuleObjects.Balanced.map_q_epi
#check ModuleObjects.Balanced.q_descMap
#check ModuleObjects.Balanced.tensor
#check ModuleObjects.Balanced.q_action
#check ModuleObjects.Balanced.q_map
#check ModuleObjects.Balanced.hom_ext
#check ModuleObjects.Balanced.l_epi
#check ModuleObjects.Balanced.r_epi
#check ModuleObjects.Balanced.l_desc
#check ModuleObjects.Balanced.r_desc
#check ModuleObjects.Balanced.associativity
#check ModuleObjects.Balanced.l_assoc
#check ModuleObjects.DualFamily.mapIso
#check ModuleObjects.DualFamily.ι_mapIso
#check ModuleObjects.Balanced.freeLeft
#check ModuleObjects.Balanced.freeRight
#check ModuleObjects.Balanced.unit
#check ModuleObjects.Balanced.leftUnit
#check ModuleObjects.Balanced.rightUnit
#check ModuleObjects.Balanced.assoc_natural
#check ModuleObjects.Balanced.ll_epi
#check ModuleObjects.Balanced.pentagon_law
#check ModuleObjects.Balanced.triangle_law
#check ModuleObjects.Balanced.monoidal
#check ModuleObjects.Balanced.q_associator
#check ModuleObjects.Balanced.q_smul
#check ModuleObjects.Balanced.preadditive
#check ModuleObjects.Balanced.linear
#check ModuleObjects.Balanced.forgetLax
#check ModuleObjects.Balanced.extension
#check ModuleObjects.Balanced.adj
#check ModuleObjects.Balanced.free_ext
#check ModuleObjects.Balanced.delta_iso
#check ModuleObjects.Balanced.extensionMonoidal
#check ModuleObjects.Balanced.extension_μ
#check ModuleObjects.Balanced.monoidalAdj
#check ModuleObjects.Balanced.freeIso
#check ModuleObjects.Balanced.freeComparison
#check ModuleObjects.Balanced.comparison
#check ModuleObjects.Balanced.liftTensor
#check ModuleObjects.Balanced.q_liftTensor
#check ModuleObjects.Balanced.lift_left
#check ModuleObjects.Balanced.lift_right
#check ModuleObjects.Balanced.lift_assoc
#check ModuleObjects.Balanced.liftMonoidal
#check ModuleObjects.Balanced.lift_μ
#check ModuleObjects.Balanced.lift_ε
#check ModuleObjects.Balanced.freeIso_tensor
#check ModuleObjects.Balanced.comparisonMonoidal

-- Abelian categories, induced exactness and preservation of colimits.
#check ModuleObjects.createsColimits
#check ModuleObjects.preservesFiniteColimits
#check ModuleObjects.createsLimits
#check ModuleObjects.preservesFiniteLimits
#check ModuleObjects.abelian
#check ModuleObjects.liftRightExact
#check ModuleObjects.liftLeftExact
#check ModuleObjects.quotient_preserves
#check ModuleObjects.Balanced.left_preserves
#check ModuleObjects.Balanced.right_preserves
#check ModuleObjects.Balanced.preservesLeft
#check ModuleObjects.Balanced.preservesRight
#check ModuleObjects.Balanced.tensorLeft_rightExact
#check ModuleObjects.Balanced.tensorRight_rightExact

-- Extend transformations off the free objects, one variable at a time.
#check ModuleObjects.Density.split
#check ModuleObjects.Density.presentation
#check ModuleObjects.Density.image
#check ModuleObjects.Density.mul_commutes
#check ModuleObjects.Density.expand
#check ModuleObjects.Density.PreservesScalars
#check ModuleObjects.Density.all_maps
#check ModuleObjects.Density.descend
#check ModuleObjects.Density.descend_free
#check ModuleObjects.Density.restriction_bijective
#check ModuleObjects.Density.whiskerLeft_mul
#check ModuleObjects.Density.mul_whiskerRight
#check ModuleObjects.Density.pre_equivalence
#check ModuleObjects.Density.pre_iso_target
#check ModuleObjects.Density.pre_prod
#check ModuleObjects.Density.pre_step
#check ModuleObjects.Density.fixHead
#check ModuleObjects.Density.fixTail
#check ModuleObjects.Density.pre_total
#check ModuleObjects.Density.change
#check ModuleObjects.Density.change_tmul
#check ModuleObjects.Density.entry_tmul
#check ModuleObjects.Density.freeBase
#check ModuleObjects.Density.freeBase_tmul
#check ModuleObjects.Density.cochainEquiv
#check ModuleObjects.Density.cochainEquiv_free
#check ModuleObjects.Density.cochainEquiv_gen

-- Proposition 3 in all degrees and for all simplex maps.
#check TensorNerve.Diagram.map_extend
#check TensorNerve.Diagram.square
#check Cosimplicial.Tangent.tensor
#check Cosimplicial.Tangent.AlgebraIso.tensor
#check ModuleObjects.Density.extend_mul
#check ModuleObjects.Density.extend_free
#check ModuleObjects.Density.cochainEquiv_act
#check ModuleObjects.Density.cochainEquiv_natural
#check ModuleObjects.Density.diagramBase
#check ModuleObjects.Density.powerBase
#check ModuleObjects.Density.powerEquiv
#check ModuleObjects.Density.powerEquiv_natural
#check TensorNerve.mapCons
#check TensorNerve.mapCons_inv
#check ModuleObjects.Density.presentWord
#check ModuleObjects.Density.quotient
#check ModuleObjects.Density.quotient_succ
#check ModuleObjects.Density.quotient_epi
#check ModuleObjects.Density.evaluate_word
#check ModuleObjects.Density.powerProjection
#check ModuleObjects.Density.powerProjection_epi
#check ModuleObjects.Density.powerEquiv_app
#check ModuleObjects.Density.foldProjection
#check ModuleObjects.Density.fold_commutes
#check ModuleObjects.Density.powerProjection_zero
#check ModuleObjects.Density.powerProjection_succ
#check ModuleObjects.Density.powerProjection_one
#check ModuleObjects.Density.powerProjection_two

-- Proposition 4 for actual automorphisms after adjoining dual numbers.
#check Cosimplicial.Tangent.tensorDual
#check Cosimplicial.Tangent.specialize
#check Cosimplicial.Tangent.specialize_natural
#check Cosimplicial.Tangent.Deformation
#check Cosimplicial.Tangent.expEquiv
#check Cosimplicial.Tangent.BasedAt
#check Cosimplicial.Tangent.basedAt_exp
#check Cosimplicial.Tangent.DeformationSpace
#check Cosimplicial.Tangent.deformationLinear
#check Cosimplicial.Tangent.deformation_add
#check Cosimplicial.Tangent.deformation_smul
#check Cosimplicial.Tangent.specializeClasses
#check Cosimplicial.Tangent.specializeClasses_apply
#check Cosimplicial.Tangent.orbitFibre
#check Cosimplicial.Tangent.comparison_iff
#check Cosimplicial.Tangent.comparisonEquiv
#check ModuleObjects.Density.dualAlgebra
#check ModuleObjects.Density.dualGroup
#check ModuleObjects.Density.dualGroup_exp
#check ModuleObjects.Density.reducePower
#check ModuleObjects.Density.reducePower_exp
#check ModuleObjects.Density.exponential
#check ModuleObjects.Density.exponential_toEnd
#check ModuleObjects.Density.powerLinear
#check ModuleObjects.Density.powerLinear_exp
#check ModuleObjects.Density.PowerFibre
#check ModuleObjects.Density.powerOrbits
#check ModuleObjects.Density.powerComparison_iff
#check ModuleObjects.Density.powerFibreEquiv
#check ModuleObjects.Density.degreeOne
#check ModuleObjects.Density.identityTwo

-- §8. The diagonal action and restriction along a bialgebra homomorphism.
#check ModuleObjects.Diagonal.external
#check ModuleObjects.Diagonal.external_tmul
#check ModuleObjects.Diagonal.interchange
#check ModuleObjects.Diagonal.external_comm
#check ModuleObjects.Diagonal.external_left
#check ModuleObjects.Diagonal.external_right
#check ModuleObjects.Diagonal.external_assoc
#check ModuleObjects.Diagonal.tensor
#check ModuleObjects.Diagonal.tensor_ρ
#check ModuleObjects.Diagonal.assoc_action
#check ModuleObjects.Diagonal.monoidal
#check ModuleObjects.Diagonal.forgetMonoidal
#check ModuleObjects.Diagonal.linear
#check ModuleObjects.Diagonal.hom_tensor
#check ModuleObjects.Diagonal.leftColimits
#check ModuleObjects.Diagonal.rightColimits
#check ModuleObjects.Diagonal.leftLimits
#check ModuleObjects.Diagonal.rightLimits
#check ModuleObjects.Diagonal.pull
#check ModuleObjects.Diagonal.pullMonoidal
#check ModuleObjects.Diagonal.pull_μ
#check ModuleObjects.Diagonal.pull_ε
#check ModuleObjects.Diagonal.inclusion
#check ModuleObjects.Diagonal.inclusion_injective
#check ModuleObjects.Diagonal.in_range
#check ModuleObjects.Diagonal.inclusion_act
#check ModuleObjects.Diagonal.invariant

-- Proposition 7. Regular generators, the comparison in every degree and invariants.
#check ModuleObjects.Diagonal.Bar.power
#check ModuleObjects.Diagonal.Bar.diagonal
#check ModuleObjects.Diagonal.Bar.pair
#check ModuleObjects.Diagonal.Bar.action
#check ModuleObjects.Diagonal.Bar.action_pair
#check ModuleObjects.Diagonal.Bar.action_diagonal
#check ModuleObjects.Diagonal.Bar.representation
#check ModuleObjects.Diagonal.Bar.representation_app
#check ModuleObjects.Diagonal.Bar.representation_diagonal
#check ModuleObjects.Diagonal.Bar.regular
#check ModuleObjects.Diagonal.Bar.fromReg
#check ModuleObjects.Diagonal.Bar.fromReg_one
#check ModuleObjects.Diagonal.Bar.carrier
#check ModuleObjects.Diagonal.Bar.vector
#check ModuleObjects.Diagonal.Bar.action_vector
#check ModuleObjects.Diagonal.Bar.generated
#check ModuleObjects.Diagonal.Bar.read
#check ModuleObjects.Diagonal.Bar.read_injective
#check ModuleObjects.Diagonal.Bar.equiv
#check ModuleObjects.Diagonal.Bar.equiv_app
#check ModuleObjects.Diagonal.Bar.equiv_symm
#check ModuleObjects.Diagonal.Bar.centralizer
#check ModuleObjects.Diagonal.Bar.mem_centralizer
#check ModuleObjects.Diagonal.Bar.in_range_iff
#check ModuleObjects.Diagonal.Bar.restrictEquiv
#check ModuleObjects.Diagonal.Bar.identityEquiv
#check ModuleObjects.Diagonal.Bar.barAct
#check ModuleObjects.Diagonal.Bar.restrictEquiv_act
#check ModuleObjects.Diagonal.Bar.barAct_mem
#check ModuleObjects.Diagonal.Bar.algebra
#check ModuleObjects.Diagonal.Bar.invariants
#check ModuleObjects.Diagonal.Bar.comparison
#check ModuleObjects.Diagonal.Bar.powerComparison
#check ModuleObjects.Diagonal.Bar.restriction
#check ModuleObjects.Diagonal.Bar.powerRestriction
#check ModuleObjects.Diagonal.Bar.powerIdentity

-- Images of intervals, then the cofaces and codegeneracies on the generating factors.
#check TensorNerve.cons_append
#check TensorNerve.cons_extend
#check ModuleObjects.Diagonal.Bar.interval
#check ModuleObjects.Diagonal.Bar.interval_self
#check ModuleObjects.Diagonal.Bar.interval_total
#check ModuleObjects.Diagonal.Bar.block
#check ModuleObjects.Diagonal.Bar.block_succ
#check ModuleObjects.Diagonal.Bar.block_prefix
#check ModuleObjects.Diagonal.Bar.action_interval
#check ModuleObjects.Diagonal.Bar.act_diagonal
#check ModuleObjects.Diagonal.Bar.act_interval
#check ModuleObjects.Diagonal.Bar.slot
#check ModuleObjects.Diagonal.Bar.slot_zero
#check ModuleObjects.Diagonal.Bar.slot_succ
#check ModuleObjects.Diagonal.Bar.slot_ext
#check ModuleObjects.Diagonal.Bar.barAct_interval
#check ModuleObjects.Diagonal.Bar.barAct_slot
#check ModuleObjects.Diagonal.Bar.barAct_unique
#check ModuleObjects.Diagonal.Bar.unary
#check ModuleObjects.Diagonal.Bar.binary
#check ModuleObjects.Diagonal.Bar.diagonal_two
#check ModuleObjects.Diagonal.Bar.distribute_tmul
#check ModuleObjects.Diagonal.Bar.interval_split
#check ModuleObjects.Diagonal.Bar.interval_sum
#check ModuleObjects.Diagonal.Bar.face_before
#check ModuleObjects.Diagonal.Bar.face_at
#check ModuleObjects.Diagonal.Bar.face_sum
#check ModuleObjects.Diagonal.Bar.face_after
#check ModuleObjects.Diagonal.Bar.degeneracy_before
#check ModuleObjects.Diagonal.Bar.degeneracy_at
#check ModuleObjects.Diagonal.Bar.degeneracy_after

-- First cohomology of the forgetful, restriction and identity functors.
#check ModuleObjects.Diagonal.Bar.commutative
#check ModuleObjects.Diagonal.Bar.commutative_id
#check ModuleObjects.Diagonal.Bar.groupComparison
#check ModuleObjects.Diagonal.Bar.unary_one
#check ModuleObjects.Diagonal.Bar.unary_product
#check ModuleObjects.Diagonal.Bar.groupLike_iff
#check ModuleObjects.Diagonal.Bar.groupLikes
#check ModuleObjects.Diagonal.Bar.unary_cycle
#check ModuleObjects.Diagonal.Bar.unaryCycles
#check ModuleObjects.Diagonal.Bar.boundary_bot
#check ModuleObjects.Diagonal.Bar.hOne
#check ModuleObjects.Diagonal.Bar.powerHOne
#check ModuleObjects.Diagonal.Bar.embed
#check ModuleObjects.Diagonal.Bar.in_embed
#check ModuleObjects.Diagonal.Bar.restrictGroup
#check ModuleObjects.Diagonal.Bar.invariantBoundary_bot
#check ModuleObjects.Diagonal.Bar.mem_relativeGroupLikes
#check ModuleObjects.Diagonal.Bar.restrictHOne
#check ModuleObjects.Diagonal.Bar.identityHOne

-- Degree-two normalization for cosimplicial groups and the bar complex.
#check Cosimplicial.middle_degeneracy
#check Cosimplicial.degeneracies
#check Cosimplicial.NormalTwo
#check Cosimplicial.normalTwo_iff
#check Cosimplicial.normal_gauge
#check Cosimplicial.normal_gauge_iff
#check Cosimplicial.adjustment
#check Cosimplicial.exists_normal_two
#check Cosimplicial.representative_normal
#check ModuleObjects.Diagonal.Bar.ternary
#check ModuleObjects.Diagonal.Bar.lastPair
#check ModuleObjects.Diagonal.Bar.firstPair
#check ModuleObjects.Diagonal.Bar.firstDelta
#check ModuleObjects.Diagonal.Bar.lastDelta
#check ModuleObjects.Diagonal.Bar.firstEps
#check ModuleObjects.Diagonal.Bar.lastEps
#check ModuleObjects.Diagonal.Bar.binary_zero
#check ModuleObjects.Diagonal.Bar.binary_one
#check ModuleObjects.Diagonal.Bar.binary_two
#check ModuleObjects.Diagonal.Bar.binary_three
#check ModuleObjects.Diagonal.Bar.binary_firstEps
#check ModuleObjects.Diagonal.Bar.binary_lastEps
#check ModuleObjects.Diagonal.Bar.TwistEquation
#check ModuleObjects.Diagonal.Bar.Normalized
#check ModuleObjects.Diagonal.Bar.binary_cycle
#check ModuleObjects.Diagonal.Bar.binary_normal
#check ModuleObjects.Diagonal.Bar.gauge_equation
#check ModuleObjects.Diagonal.Bar.binary_gauge
#check ModuleObjects.Diagonal.Bar.normal_binary_gauge
#check ModuleObjects.Diagonal.Bar.Twist
#check ModuleObjects.Diagonal.Bar.H₂
#check ModuleObjects.Diagonal.Bar.twist_normalization
#check ModuleObjects.Diagonal.Bar.twistClass
#check ModuleObjects.Diagonal.Bar.twistClass_eq
#check ModuleObjects.Diagonal.Bar.twistClass_surjective
#check ModuleObjects.Diagonal.Bar.twistEquiv

-- Conjugating the coproduct and comparing the resulting bialgebras.
#check ModuleObjects.Diagonal.Bar.innerAut
#check ModuleObjects.Diagonal.Bar.inner_fixed
#check ModuleObjects.Diagonal.Bar.map_inner
#check ModuleObjects.Diagonal.Bar.twistedDelta
#check ModuleObjects.Diagonal.Bar.twistedDelta_apply
#check ModuleObjects.Diagonal.Bar.twist_first
#check ModuleObjects.Diagonal.Bar.twist_last
#check ModuleObjects.Diagonal.Bar.twist_coassoc
#check ModuleObjects.Diagonal.Bar.weight
#check ModuleObjects.Diagonal.Bar.counits_scalar
#check ModuleObjects.Diagonal.Bar.normalized_iff_weight
#check ModuleObjects.Diagonal.Bar.twist_counits
#check ModuleObjects.Diagonal.Bar.twistedBialgebra
#check ModuleObjects.Diagonal.Bar.twisted_comul
#check ModuleObjects.Diagonal.Bar.twisted_counit
#check ModuleObjects.Diagonal.Bar.inner_twistedDelta
#check ModuleObjects.Diagonal.Bar.gaugeIso
#check ModuleObjects.Diagonal.Bar.gaugeIso_apply

-- The one-sided twist and its canonical map.
#check ModuleObjects.Diagonal.Bar.Galois.Equivariant
#check ModuleObjects.Diagonal.Bar.Galois.right
#check ModuleObjects.Diagonal.Bar.Galois.right_equivariant
#check ModuleObjects.Diagonal.Bar.Galois.eq_right
#check ModuleObjects.Diagonal.Bar.Galois.coassoc_inv
#check ModuleObjects.Diagonal.Bar.Galois.augmentation
#check ModuleObjects.Diagonal.Bar.Galois.normalized_augmentation
#check ModuleObjects.Diagonal.Bar.Galois.coalgebra
#check ModuleObjects.Diagonal.Bar.Galois.canonical
#check ModuleObjects.Diagonal.Bar.Galois.canonical_tmul
#check ModuleObjects.Diagonal.Bar.Galois.canonical_eq
#check ModuleObjects.Diagonal.Bar.Galois.twist_bijective
#check ModuleObjects.Diagonal.Bar.Galois.bijective_iff
#check ModuleObjects.Diagonal.Bar.Galois.translation
#check ModuleObjects.Diagonal.Bar.Galois.translation_cancel
#check ModuleObjects.Diagonal.Bar.Galois.standardEquiv
#check ModuleObjects.Diagonal.Bar.Galois.standard_bijective
#check ModuleObjects.Diagonal.Bar.Galois.galois
#check ModuleObjects.Diagonal.Bar.Galois.galois_iff
#check ModuleObjects.Diagonal.Bar.Galois.counit_unique
#check ModuleObjects.Diagonal.Bar.Galois.coalgebra_ext
#check ModuleObjects.Diagonal.Bar.Galois.ofSolution_comul
#check ModuleObjects.Diagonal.Bar.Galois.ofSolution_counit
#check ModuleObjects.Diagonal.Bar.Galois.recover_inv
#check ModuleObjects.Diagonal.Bar.Galois.regularEquiv

-- Recovery and change of generator on an arbitrary regular module.
#check ModuleObjects.Diagonal.Bar.Galois.operation
#check ModuleObjects.Diagonal.Bar.Galois.ModuleCoalgebra
#check ModuleObjects.Diagonal.Bar.Galois.galoisMap
#check ModuleObjects.Diagonal.Bar.Galois.galoisMap_formula
#check ModuleObjects.Diagonal.Bar.Galois.onBoth
#check ModuleObjects.Diagonal.Bar.Galois.transfer_equivariant
#check ModuleObjects.Diagonal.Bar.Galois.transfer_galois
#check ModuleObjects.Diagonal.Bar.Galois.transfer_bijective
#check ModuleObjects.Diagonal.Bar.Galois.value_unit
#check ModuleObjects.Diagonal.Bar.Galois.solution_inv
#check ModuleObjects.Diagonal.Bar.Galois.solution_comul
#check ModuleObjects.Diagonal.Bar.Galois.solution_counit
#check ModuleObjects.Diagonal.Bar.Galois.counit_smul
#check ModuleObjects.Diagonal.Bar.Galois.reconstruction
#check ModuleObjects.Diagonal.Bar.Galois.exists_move
#check ModuleObjects.Diagonal.Bar.Galois.change_generator
#check ModuleObjects.Diagonal.Bar.Galois.classAt
#check ModuleObjects.Diagonal.Bar.Galois.classAt_eq
#check ModuleObjects.Diagonal.Bar.Galois.generator_normal
#check ModuleObjects.Diagonal.Bar.Galois.exists_normal_generator

-- The two outer groups, the bialgebra lift condition and the kernel.
#check ModuleObjects.Diagonal.Bar.Outer.bialgebraAut
#check ModuleObjects.Diagonal.Bar.Outer.inner
#check ModuleObjects.Diagonal.Bar.Outer.biInner
#check ModuleObjects.Diagonal.Bar.Outer.biInner_normal
#check ModuleObjects.Diagonal.Bar.Outer.AlgebraOuter
#check ModuleObjects.Diagonal.Bar.Outer.BialgebraOuter
#check ModuleObjects.Diagonal.Bar.Outer.out
#check ModuleObjects.Diagonal.Bar.Outer.lifts
#check ModuleObjects.Diagonal.Bar.Outer.project
#check ModuleObjects.Diagonal.Bar.Outer.project_range
#check ModuleObjects.Diagonal.Bar.Outer.defect
#check ModuleObjects.Diagonal.Bar.Outer.mem_lifts
#check ModuleObjects.Diagonal.Bar.Outer.defect_invariant
#check ModuleObjects.Diagonal.Bar.Outer.defect_mul
#check ModuleObjects.Diagonal.Bar.Outer.defect_eq
#check ModuleObjects.Diagonal.Bar.Outer.project_eq_one

-- The pointed kernel in degree two is a group, canonically isomorphic to the outer kernel.
#check ModuleObjects.Diagonal.Bar.Outer.ambient_gauge
#check ModuleObjects.Diagonal.Bar.Outer.ambient_mem
#check ModuleObjects.Diagonal.Bar.Outer.unary_mem
#check ModuleObjects.Diagonal.Bar.Outer.invariant
#check ModuleObjects.Diagonal.Bar.Outer.cocycle
#check ModuleObjects.Diagonal.Bar.Outer.toH
#check ModuleObjects.Diagonal.Bar.Outer.embed_boundary
#check ModuleObjects.Diagonal.Bar.Outer.same_kernel
#check ModuleObjects.Diagonal.Bar.Outer.forgetClass_eq
#check ModuleObjects.Diagonal.Bar.Outer.mem_range
#check ModuleObjects.Diagonal.Bar.Outer.barKernelEquiv
#check ModuleObjects.Diagonal.Bar.Outer.forgetH
#check ModuleObjects.Diagonal.Bar.Outer.kernel
#check ModuleObjects.Diagonal.Bar.Outer.mem_kernel
#check ModuleObjects.Diagonal.Bar.Outer.kernelEquiv
#check ModuleObjects.Diagonal.Bar.Outer.kernelEquiv_apply
#check ModuleObjects.Diagonal.Bar.Outer.underlyingTwo_app
#check ModuleObjects.Diagonal.Bar.Outer.underlyingTwo_cycle
#check ModuleObjects.Diagonal.Bar.Outer.forgetH_mk

-- The stabilizer acts in any coordinates. For modules it conjugates primitive elements.
#check Cosimplicial.Tangent.AlgebraIso.stabilizer
#check Cosimplicial.Tangent.AlgebraIso.diagonal_map
#check Cosimplicial.Tangent.AlgebraIso.onCycles_map
#check Cosimplicial.Tangent.AlgebraIso.equivariant
#check Cosimplicial.Tangent.AlgebraIso.same_fibre
#check Cosimplicial.Tangent.AlgebraIso.fibre
#check Cosimplicial.Tangent.AlgebraIso.fibre_compare
#check ModuleObjects.Diagonal.Bar.unary_primitive
#check ModuleObjects.Diagonal.Bar.zero_d
#check ModuleObjects.Diagonal.Bar.primitiveCycles
#check ModuleObjects.Diagonal.Bar.primitiveClasses
#check ModuleObjects.Diagonal.Bar.primitiveEquiv
#check ModuleObjects.Diagonal.Bar.primitive_cup
#check ModuleObjects.Diagonal.Bar.primitiveLie
#check ModuleObjects.Diagonal.Bar.primitiveLieEquiv
#check ModuleObjects.Diagonal.Bar.Residual.groupLike_diagonal
#check ModuleObjects.Diagonal.Bar.Residual.onCycles_binary
#check ModuleObjects.Diagonal.Bar.Residual.primitive_conj
#check ModuleObjects.Diagonal.Bar.Residual.conjugatePrimitive
#check ModuleObjects.Diagonal.Bar.Residual.moves_cup
#check ModuleObjects.Diagonal.Bar.Residual.alternating_d
#check ModuleObjects.Diagonal.Bar.Residual.alternate
#check ModuleObjects.Diagonal.Bar.Residual.alternate_cup
#check ModuleObjects.Diagonal.Bar.Residual.toFull
#check ModuleObjects.Diagonal.Bar.Residual.barFibre
#check ModuleObjects.Diagonal.Bar.Residual.barFibre_compare
#check ModuleObjects.Diagonal.Bar.Residual.pairClass
#check ModuleObjects.Diagonal.Bar.Residual.same_class
#check ModuleObjects.Diagonal.Bar.Residual.comparison_zero
#check ModuleObjects.Diagonal.Bar.Residual.powerAlternate_pair

-- Proposition 4 fails for the full fibre even over a field, already in degree two.
#check ModuleObjects.Diagonal.Bar.Residual.Free
#check ModuleObjects.Diagonal.Bar.Residual.evaluate
#check ModuleObjects.Diagonal.Bar.Residual.hom_ext
#check ModuleObjects.Diagonal.Bar.Residual.coproduct
#check ModuleObjects.Diagonal.Bar.Residual.groupLike_g
#check ModuleObjects.Diagonal.Bar.Residual.primitive_x
#check ModuleObjects.Diagonal.Bar.Residual.read_letters
#check ModuleObjects.Diagonal.Bar.Residual.letters_injective
#check ModuleObjects.Diagonal.Bar.Residual.coefficient_word
#check ModuleObjects.Diagonal.Bar.Residual.orbit
#check ModuleObjects.Diagonal.Bar.Residual.orbit_val
#check ModuleObjects.Diagonal.Bar.Residual.detect_alternation
#check ModuleObjects.Diagonal.Bar.Residual.family
#check ModuleObjects.Diagonal.Bar.Residual.coordinate_family
#check ModuleObjects.Diagonal.Bar.Residual.independent
#check ModuleObjects.Diagonal.Bar.Residual.same_point
#check ModuleObjects.Diagonal.Bar.Residual.different
#check ModuleObjects.Diagonal.Bar.Residual.counterexample
#check ModuleObjects.Diagonal.Bar.Residual.no_addition

-- Page 21. The complex for a twisted functor is the bar complex of the twisted bialgebra.
#check TensorNerve.strings_equivalence
#check TensorNerve.mapStrings
#check TensorNerve.imageComp
#check TensorNerve.extend_comp_image
#check TensorNerve.restrictStrings_app
#check TensorNerve.precompose
#check TensorNerve.precomposePowers
#check ModuleObjects.Diagonal.Bar.Change.inverse_equation
#check ModuleObjects.Diagonal.Bar.Change.left_path
#check ModuleObjects.Diagonal.Bar.Change.right_path
#check ModuleObjects.Diagonal.Bar.Change.comparison_assoc
#check ModuleObjects.Diagonal.Bar.Change.Form
#check ModuleObjects.Diagonal.Bar.Change.transfer
#check ModuleObjects.Diagonal.Bar.Change.inverseAction
#check ModuleObjects.Diagonal.Bar.Change.intertwines
#check ModuleObjects.Diagonal.Bar.Change.tensorIso
#check ModuleObjects.Diagonal.Bar.Change.scalar_counits
#check ModuleObjects.Diagonal.Bar.Change.left_scalar
#check ModuleObjects.Diagonal.Bar.Change.right_scalar
#check ModuleObjects.Diagonal.Bar.Change.scalarUnit
#check ModuleObjects.Diagonal.Bar.Change.core
#check ModuleObjects.Diagonal.Bar.Change.transfer_μ
#check ModuleObjects.Diagonal.Bar.Change.transfer_ε
#check ModuleObjects.Diagonal.Bar.Change.twisted
#check ModuleObjects.Diagonal.Bar.Change.underlying
#check ModuleObjects.Diagonal.Bar.Change.twisted_μ
#check ModuleObjects.Diagonal.Bar.Change.twisted_ε
#check ModuleObjects.Diagonal.Bar.Change.barComparison
#check ModuleObjects.Diagonal.Bar.Change.tupleComparison

-- The tensorator represents the specified cocycle, and gauges give the specified isomorphisms.
#check ModuleObjects.Diagonal.Bar.Change.unaryOperator
#check ModuleObjects.Diagonal.Bar.Change.unaryOperator_app
#check ModuleObjects.Diagonal.Bar.Change.binaryOperator
#check ModuleObjects.Diagonal.Bar.Change.binaryOperator_tmul
#check ModuleObjects.Diagonal.Bar.Change.binaryOperator_app
#check ModuleObjects.Diagonal.Bar.Change.structureAt
#check ModuleObjects.Diagonal.Bar.Change.twisting_operator
#check ModuleObjects.Diagonal.Bar.Change.twisting_cocycle
#check ModuleObjects.Diagonal.Bar.Change.structure_class
#check ModuleObjects.Diagonal.Bar.Change.normalized_class
#check ModuleObjects.Diagonal.Bar.Change.unitsAction
#check ModuleObjects.Diagonal.Bar.Change.unitsAction_app
#check ModuleObjects.Diagonal.Bar.Change.external_faithful
#check ModuleObjects.Diagonal.Bar.Change.monoidal_iff
#check ModuleObjects.Diagonal.Bar.Change.gaugeEquiv
#check ModuleObjects.Diagonal.Bar.Change.gaugeEquiv_app

-- Section 7. The displayed arrows exhibit the free bimodule functor as a left adjoint.
#check BimodulePowers.Modules
#check BimodulePowers.left
#check BimodulePowers.right
#check BimodulePowers.middle
#check BimodulePowers.ofLinear
#check BimodulePowers.project_surjective
#check BimodulePowers.pair
#check BimodulePowers.balanced
#check BimodulePowers.left_pair
#check BimodulePowers.right_pair
#check BimodulePowers.reassociate
#check BimodulePowers.factors
#check BimodulePowers.desc_pair
#check BimodulePowers.free
#check BimodulePowers.generator
#check BimodulePowers.front
#check BimodulePowers.front_tmul
#check BimodulePowers.onGenerator_apply
#check BimodulePowers.freeHom
#check BimodulePowers.freeEnd
#check BimodulePowers.freeEnd_tmul
#check BimodulePowers.freeAdjunction
#check BimodulePowers.freeAdjunction_unit
#check BimodulePowers.freeAdjunction_counit
#check BimodulePowers.underlying_surjective
#check BimodulePowers.projective_generator
#check BimodulePowers.Reverse.contract
#check BimodulePowers.Reverse.finite_projective
#check BimodulePowers.Reverse.polynomial

-- Proposition 6. All natural endomorphisms are central tensors.
#check BimodulePowers.power
#check BimodulePowers.centre
#check BimodulePowers.slot
#check BimodulePowers.generate
#check BimodulePowers.central_iff
#check BimodulePowers.word
#check BimodulePowers.raw
#check BimodulePowers.π_surjective
#check BimodulePowers.π_natural
#check BimodulePowers.act
#check BimodulePowers.act_join
#check BimodulePowers.act_natural
#check BimodulePowers.π_first
#check BimodulePowers.rightAt
#check BimodulePowers.π_last
#check BimodulePowers.rightAt_act
#check BimodulePowers.Balanced
#check BimodulePowers.π_balanced
#check BimodulePowers.Balanced.factors
#check BimodulePowers.Balanced.lift_π
#check BimodulePowers.balanced_iff
#check BimodulePowers.action_π
#check BimodulePowers.action_natural
#check BimodulePowers.onWords
#check BimodulePowers.onWords_apply
#check BimodulePowers.sample
#check BimodulePowers.origin
#check BimodulePowers.carrier
#check BimodulePowers.carrier_act
#check BimodulePowers.value
#check BimodulePowers.value_onWords
#check BimodulePowers.generated
#check BimodulePowers.recover
#check BimodulePowers.value_central
#check BimodulePowers.onWords_value
#check BimodulePowers.tupleEquiv
#check BimodulePowers.diagramEquiv
#check BimodulePowers.diagramEquiv_symm
#check BimodulePowers.powerEquiv
#check BimodulePowers.powerEquiv_app

-- Multiply all labels at a repeated vertex in order and insert one at a missed vertex.
#check BimodulePowers.contract
#check BimodulePowers.contract_join
#check BimodulePowers.contract_id
#check BimodulePowers.push
#check BimodulePowers.push_join
#check BimodulePowers.push_slot
#check BimodulePowers.Coordinates
#check BimodulePowers.Coordinates.restrict
#check BimodulePowers.glue_extend
#check BimodulePowers.initial_first
#check BimodulePowers.initial_mul
#check BimodulePowers.Coordinates.addVertex
#check BimodulePowers.labels_carrier
#check BimodulePowers.standard_total
#check BimodulePowers.Coordinates.realize
#check BimodulePowers.specialization
#check BimodulePowers.Coordinates.evaluate
#check BimodulePowers.Coordinates.evaluate_act
#check BimodulePowers.value_act
#check BimodulePowers.centreMap_val
#check BimodulePowers.push_central
#check BimodulePowers.algebra
#check BimodulePowers.commutative
#check BimodulePowers.comparison
#check BimodulePowers.powerComparison
#check BimodulePowers.powerComparison_app
#check BimodulePowers.insertAlg
#check BimodulePowers.insertAlg_slot
#check BimodulePowers.face
#check BimodulePowers.pureTensor
#check BimodulePowers.pure_induction
#check BimodulePowers.insertAlg_pure
#check BimodulePowers.face_pure
#check BimodulePowers.combine_first
#check BimodulePowers.merge_at
#check BimodulePowers.combine_pure
#check BimodulePowers.degeneracy
#check BimodulePowers.degeneracy_pure

-- Cohomology of tensor automorphisms and the commutative specialization.
#check Cosimplicial.Abelian.complex
#check Cosimplicial.Abelian.d_apply
#check Cosimplicial.Abelian.d_product
#check Cosimplicial.Abelian.d_zero_iff
#check Cosimplicial.Abelian.cls_succ
#check Cosimplicial.GroupIso.trans
#check Cosimplicial.GroupIso.cycleSubgroup
#check Cosimplicial.Abelian.cycleEquiv
#check Cosimplicial.Abelian.toClass_surjective
#check Cosimplicial.Abelian.toClass_ker
#check Cosimplicial.Abelian.zeroEquiv
#check Cosimplicial.Abelian.cohomologyEquiv
#check Cosimplicial.Abelian.cohomologyEquiv_mk
#check BimodulePowers.centralUnits
#check BimodulePowers.powerUnits
#check BimodulePowers.powerUnits_apply
#check BimodulePowers.powerCommutative
#check BimodulePowers.zeroComparison
#check BimodulePowers.cohomologyComparison
#check BimodulePowers.Amitsur.full
#check BimodulePowers.Amitsur.map_apply
#check BimodulePowers.Amitsur.units
#check BimodulePowers.Amitsur.complex
#check BimodulePowers.Amitsur.H
#check BimodulePowers.Amitsur.face
#check BimodulePowers.Amitsur.degeneracy
#check BimodulePowers.Amitsur.groupComparison
#check BimodulePowers.Amitsur.zeroEquiv
#check BimodulePowers.Amitsur.cohomologyEquiv
