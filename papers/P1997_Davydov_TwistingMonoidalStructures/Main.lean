/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.GaugeCounterexample
public import CatLib.Algebra.Cosimplicial.Range
public import CatLib.Algebra.Cosimplicial.Tangent.Orbits
public import CatLib.Algebra.Cosimplicial.Tangent.Total
public import CatLib.CategoryTheory.Abelian.Endomorphisms.FiniteHoms
public import CatLib.CategoryTheory.Abelian.Endomorphisms.IntegerAction
public import CatLib.CategoryTheory.Linear.ModuleObjects.AdjunctionExamples
public import CatLib.CategoryTheory.Linear.ModuleObjects.Infinitesimal
public import CatLib.CategoryTheory.Linear.ModuleObjects.Polynomial
public import CatLib.CategoryTheory.Linear.ModuleObjects.PositiveCharacteristic
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Consecutive
public import CatLib.CategoryTheory.Monoidal.TensorNerve.PowerClasses
public import CatLib.CategoryTheory.Monoidal.Twisting.TwistedUnit
public import CatLib.FusionCategory.Deformation.FunctorInfinitesimal
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator

/-! # Twisting of monoidal structures

A. A. Davydov (1997). [Source](https://arxiv.org/abs/q-alg/9703001v1)

Evaluate at a generator, recover twisting classes from all tensor powers, determine the range of gauge preservation, compute the tangent fibre and characterize degree-one base change.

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
