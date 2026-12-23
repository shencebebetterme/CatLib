/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:36:49 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.TensorRotation
public import CatLib.FusionCategory.Indicators.AdjointDrinfeld
public import CatLib.TensorCategory.Center.FreeCoefficients
public import CatLib.FusionCategory.Indicators.FreePeriod
public import CatLib.TensorCategory.Pivotal.Cover.Composition
public import CatLib.HopfAlgebra.Indicators.AdjointRotation
public import CatLib.HopfAlgebra.Indicators.PivotalRegular
public import CatLib.HopfAlgebra.Indicators.RegularDual
public import CatLib.HopfAlgebra.Indicators.RegularTransport
public import CatLib.HopfAlgebra.Indicators.AdjointFormula
public import CatLib.HopfAlgebra.Indicators.GroupWinding
public import CatLib.HopfAlgebra.QuantumPlane.Center
public import CatLib.HopfAlgebra.QuantumPlane.Trace
public import CatLib.HopfAlgebra.QuantumPlane.Integral

/-! # The pivotal cover and Frobenius-Schur indicators

Kenichi Shimizu, [arXiv:1309.4539v4](https://arxiv.org/abs/1309.4539v4).
-/

open CatLib FusionCenter PivotalPair

-- Section 3. Duality comparisons.
#check Frobenius.PivotalTransport.doubleComparison
#check comparison_natural
#check rightMate
#check rightMate_eq
#check leftMate
#check leftMate_eq

-- Theorems 4.2 and 4.3.
#check PivotalPair
#check PivotalPair.forget
#check forgetMonoidal
#check PivotalPair.rigid
#check pivotal
#check pivotal_dim
#check Preserves
#check Over.functor
#check Over.forget_eq
#check Over.preserves_iff
#check liftOver
#check universal

-- Functoriality on tensor functors, Corollary 4.7 and Theorem 4.10.
#check PivotalPair.image
#check PivotalPair.map
#check map_preserves
#check map_equivalence
#check coinduce
#check coinduceEquiv
#check PivotalPair.liftRight
#check induce
#check induceEquiv
#check PivotalPair.liftLeft

-- Definition 5.1 and formulas (5.1) to (5.3).
#check rotate
#check rotate_pairings
#check step
#check positive
#check closure_dual
#check indicator
#check indicator_iso
#check indicator_dual
#check indicator_scale
#check step_pivotal

-- Theorems 5.2, 5.3 and 5.6.
#check rotate_map
#check word_append
#check step_map
#check positive_map
#check indicator_map
#check traceInvariant
#check independent
#check traceInvariant_map

-- Section 6. Theorems 6.1 and 6.2.
#check PivotalPair.adjoint
#check finiteAdjoint
#check coinduce_unit
#check adjoint_pivotal
#check forgetSquare
#check adjointIso
#check adjoint_indicator
#check adjoint_period

-- Theorem 6.7 and Corollaries 6.9 and 6.10 on the adjoint object.
#check rotate_with
#check rotate_tensor
#check rotate_move
#check rotate_end
#check block_step
#check step_block
#check full_turn
#check iterLift
#check iterLift_natural
#check iterLift_tensor
#check PivotalPair.Return
#check Return.word_eq
#check turns
#check step_period
#check Crosses.iterate
#check Crosses.comm
#check image_crosses
#check adjoint_lift
#check adjoint_power
#check adjoint_order
#check trace_mem_roots
#check adjoint_periodic
#check adjoint_mem_roots

-- Equation (6.11) in one variable and Theorem 6.8.
#check actionEquiv
#check actionEquiv_apply
#check evaluate_turn
#check oneEquiv
#check step_single
#check oneEquiv_step
#check oneEquiv_pow
#check adjoint_single
#check finite_single

-- Equation (6.14) and the unconditional finite tensor category statements.
#check Radford.cancelDual_nat
#check Radford.cancelDual_tensor
#check Radford.cancelDouble
#check Radford.cancelDouble_tensor
#check Radford.cancelPower
#check Radford.doublePeriod
#check Radford.period_of_distinguished
#check Radford.exists_period
#check Radford.periodDiff
#check Radford.doubleDualOrder_pos
#check Radford.doubleDualOrder_spec
#check Radford.doubleDualOrder_dvd
#check Radford.doubleDualOrder_dvd_twice
#check Return.ofComparison
#check leastReturn
#check finite_period
#check finite_periodic
#check finite_mem_roots

-- Proposition 6.4, Equation (6.9), Proposition 6.6 and Theorem 6.7 via the right adjoint.
#check centerDrinfeld_unit
#check coinduce_drinfeld
#check adjoint_drinfeld
#check CentralEnd.Strands.families_app
#check CentralEnd.Strands.coefficient_app
#check CentralEnd.Strands.slideEquiv_app
#check CentralEnd.Strands.extendEquiv
#check CentralEnd.Strands.extendEquiv_app
#check CentralEnd.Strands.Actions
#check CentralEnd.Strands.appendAction
#check CentralEnd.Strands.action
#check CentralEnd.Strands.tensorEquiv
#check CentralEnd.Strands.tensorEquiv_app
#check crossing_square
#check evaluation_square
#check slide_square
#check action_square
#check tensor_turn
#check tensorRotation
#check tensorRotation_pow
#check tensorRotation_full
#check tensorRotation_period
#check tensorRotation_trace
#check finite_tensor_order

-- Proposition 6.5, the left adjoint construction of (6.10).
#check HopfDouble.Universal.through_natural
#check HopfDouble.Universal.strand_app
#check HopfDouble.Universal.prependEquiv
#check HopfDouble.Universal.cons
#check HopfDouble.Universal.cons_app
#check HopfDouble.Centralizer.coefficient_app
#check HopfDouble.Centralizer.through_eq
#check HopfDouble.Centralizer.coefficients
#check HopfDouble.Centralizer.coefficients_cons
#check HopfDouble.Centralizer.word
#check HopfDouble.Centralizer.phi
#check HopfDouble.Centralizer.phi_app
#check HopfDouble.Centralizer.finite

-- Remark 4.11, Proposition 6.6 and Theorem 6.7 for the free central object.
#check dualLift
#check induceDual
#check coinduceDual
#check adjointUnitDual
#check imageUnitDual
#check appendPair
#check appendPair_hom
#check dualWord
#check wordCap
#check functional
#check functional_apply
#check barStep
#check barStep_pow
#check barStep_full
#check HopfDouble.Centralizer.freePair
#check HopfDouble.Centralizer.freeUnit
#check HopfDouble.Centralizer.freeCrossing
#check HopfDouble.Centralizer.coefficient_square
#check HopfDouble.Centralizer.word_square
#check HopfDouble.Centralizer.coefficients_square
#check HopfDouble.Centralizer.phi_turn
#check HopfDouble.Centralizer.rotation
#check HopfDouble.Centralizer.rotation_pow
#check HopfDouble.Centralizer.rotation_full
#check HopfDouble.Centralizer.freeDual
#check HopfDouble.Centralizer.invariants
#check HopfDouble.Centralizer.rotation_invariants
#check HopfDouble.Centralizer.rotation_trace
#check HopfDouble.Centralizer.rotation_period
#check HopfDouble.Centralizer.finite_order

-- Lemmas 3.1 and 3.2 and the two-dimensional functoriality of Theorem 4.6.
#check PivotalPair.comparison_cell
#check PivotalPair.double_cell
#check PivotalPair.comparison_id
#check PivotalPair.double_id
#check PivotalPair.comparison_comp
#check PivotalPair.double_comp
#check PivotalPair.cell
#check PivotalPair.cell_monoidal
#check PivotalPair.cell_id
#check PivotalPair.cell_comp
#check PivotalPair.image_id
#check PivotalPair.image_comp
#check PivotalPair.mapId
#check PivotalPair.mapComp
#check PivotalPair.map_id
#check PivotalPair.map_comp
#check PivotalPair.mapId_app
#check PivotalPair.mapComp_app
#check PivotalPair.mapId_monoidal
#check PivotalPair.mapComp_monoidal
#check PivotalPair.cell_horizontal
#check PivotalPair.cell_leftUnitor
#check PivotalPair.cell_rightUnitor
#check PivotalPair.cell_associator

-- Propositions 7.1–7.3. Hopf adjoint object and its winding traces.
#check HopfIndicator.Adjoint.coordinates
#check HopfIndicator.Adjoint.action
#check HopfIndicator.Adjoint.coproduct
#check HopfIndicator.Adjoint.contraction_comul
#check HopfIndicator.Adjoint.pivotal
#check HopfIndicator.Adjoint.pivotal_value
#check HopfIndicator.Adjoint.pivotal_inverse
#check FiniteModuleRep.invariants
#check FiniteModuleRep.invariantEquiv
#check FiniteModuleRep.rotate_tensor
#check FiniteModuleRep.cyclicMap
#check FiniteModuleRep.cyclic_step
#check FiniteModuleRep.invariantRotation_apply
#check FiniteModuleRep.trace_invariantRotation
#check HopfIndicator.Adjoint.trace_rotation
#check HopfIndicator.Adjoint.fixed_iff
#check HopfIndicator.Adjoint.centerAntipode
#check HopfIndicator.Adjoint.degreeOne
#check HopfIndicator.Adjoint.degreeOne_step
#check HopfIndicator.Adjoint.trace_center
#check HopfIndicator.Adjoint.centerAntipode_pow
#check HopfIndicator.Adjoint.periodic

-- Theorem 5.7. The regular pivotal object and the integer KMN indicators.
#check HopfIndicator.integerPower
#check HopfIndicator.integerPower_nat
#check HopfIndicator.integerPower_succ
#check HopfIndicator.integerPower_neg
#check HopfIndicator.kmn
#check HopfIndicator.kmn_succ
#check HopfIndicator.kmn_zero
#check HopfIndicator.kmn_integral
#check HopfIndicator.integral_winding
#check HopfIndicator.kmn_negative
#check HopfIndicator.IntegralCoefficient.extract_injective
#check HopfIndicator.IntegralCoefficient.dim_le
#check HopfIndicator.IntegralCoefficient.cut_lift
#check HopfIndicator.IntegralCoefficient.equiv
#check HopfIndicator.IntegralCoefficient.remove
#check HopfIndicator.close_trace
#check HopfIndicator.append_close
#check HopfIndicator.forward
#check HopfIndicator.back_trace
#check HopfIndicator.inverse_apply
#check HopfIndicator.backward
#check HopfIndicator.Regular.pair
#check HopfIndicator.Regular.bidual_value
#check HopfIndicator.Regular.regularCoeff
#check HopfIndicator.Regular.dualCoeff
#check HopfIndicator.Regular.positive_degree
#check HopfIndicator.Regular.negative_degree
#check HopfIndicator.Regular.zero_degree
#check HopfIndicator.Regular.indicator_eq

-- Equations (5.8), (5.10) and (5.11), and Remark 5.8.
#check HopfIndicator.Regular.square_integral
#check HopfIndicator.Regular.minus_one_ne_zero
#check HopfIndicator.Regular.psi_apply
#check HopfIndicator.Regular.psi_bijective
#check HopfIndicator.Regular.psi_action
#check HopfIndicator.Regular.psi_pivotal
#check HopfIndicator.Regular.dualIso
#check HopfIndicator.Regular.first
#check HopfIndicator.Regular.self_dual_iff

-- Proposition 5.10. The regular pivotal pair is preserved by tensor equivalences.
#check PivotalPair.trace_image
#check HopfIndicator.Regular.trace_detects
#check HopfIndicator.Regular.recognize
#check HopfIndicator.Regular.scalar_transport
#check HopfIndicator.Regular.ordinary_trace
#check HopfIndicator.Regular.canonical
#check HopfIndicator.Regular.underlying
#check HopfIndicator.Regular.canonical_pair
#check HopfIndicator.Regular.transport

-- Theorem 7.4. The cycles of an integer shift and the character formula.
#check HopfIndicator.Cyclic.order
#check HopfIndicator.Cyclic.size
#check HopfIndicator.Cyclic.slots
#check HopfIndicator.Cyclic.slot_apply
#check HopfIndicator.Cyclic.slot_shift
#check HopfIndicator.Cyclic.cycle
#check HopfIndicator.Cyclic.traces
#check HopfIndicator.Cyclic.basis_pure
#check HopfIndicator.Cyclic.coeff_pure
#check HopfIndicator.Cyclic.cyclic_power
#check HopfIndicator.Cyclic.act_pure
#check HopfIndicator.Cyclic.act_delta
#check HopfIndicator.Cyclic.cycles_pure
#check HopfIndicator.Cyclic.unique
#check HopfIndicator.Cyclic.cycles_delta
#check HopfIndicator.Cyclic.period_power
#check HopfIndicator.Cyclic.average_trace
#check HopfIndicator.Cyclic.formula
#check HopfIndicator.Adjoint.flipped
#check HopfIndicator.Adjoint.trace_formula
#check HopfIndicator.Adjoint.canonical
#check HopfIndicator.Adjoint.character
#check HopfIndicator.Adjoint.chiAd
#check HopfIndicator.Adjoint.evaluation_pure
#check HopfIndicator.Adjoint.evaluation_regular
#check HopfIndicator.Adjoint.formula

-- Corollary 7.5. Group algebras over any field of nonmodular characteristic.
#check HopfIndicator.GroupWinding.diagonal
#check HopfIndicator.GroupWinding.conjugate
#check HopfIndicator.GroupWinding.involutive
#check HopfIndicator.GroupWinding.canonical
#check HopfIndicator.GroupWinding.chi
#check HopfIndicator.GroupWinding.component
#check HopfIndicator.GroupWinding.formula

-- Section 7.3 and Lemma 7.7. Presentation, normal forms and the two center bases.
#check QuantumPlane.Data
#check QuantumPlane.phase_add
#check QuantumPlane.phase_eq
#check QuantumPlane.laws
#check QuantumPlane.lift_gen
#check QuantumPlane.hom_ext
#check QuantumPlane.x_left
#check QuantumPlane.y_left
#check QuantumPlane.g_left
#check QuantumPlane.x_right
#check QuantumPlane.y_right
#check QuantumPlane.g_right
#check QuantumPlane.generator_induction
#check QuantumPlane.span_normal
#check QuantumPlane.Shifts.relations
#check QuantumPlane.Shifts.vacuum
#check QuantumPlane.Shifts.independent
#check QuantumPlane.basis
#check QuantumPlane.basis_apply
#check QuantumPlane.support
#check QuantumPlane.normal_mem
#check QuantumPlane.centerOne
#check QuantumPlane.centerOne_apply
#check QuantumPlane.centerOther
#check QuantumPlane.centerOther_apply
#check QuantumPlane.finrank_centerOne
#check QuantumPlane.finrank_centerOther

-- Theorem 7.6. Hopf structure, center trace and counterexample to part (a).
#check QuantumPlane.Gaussian.lower
#check QuantumPlane.Gaussian.vanish
#check QuantumPlane.quantum_binomial
#check QuantumPlane.add_pow_root
#check QuantumPlane.phase_root
#check QuantumPlane.delta_laws
#check QuantumPlane.coproduct_torus
#check QuantumPlane.augmentation_torus
#check QuantumPlane.bialgebra
#check QuantumPlane.comul_gen
#check QuantumPlane.counit_gen
#check QuantumPlane.opposite_laws
#check QuantumPlane.antiHom_torus
#check QuantumPlane.hopf
#check QuantumPlane.antipode_gen
#check QuantumPlane.antipode_torus
#check QuantumPlane.square_x
#check QuantumPlane.square_y
#check QuantumPlane.square_mon
#check QuantumPlane.phase_sum
#check QuantumPlane.winding
#check QuantumPlane.fixed_top
#check QuantumPlane.spectrum
#check QuantumPlane.traceOne
#check QuantumPlane.traceOther
#check QuantumPlane.indicatorOne
#check QuantumPlane.indicatorOther
#check QuantumPlane.printed_failure

-- Remark 5.9 and equation (1.5). Free and cofree pivotal objects, Frobenius obstruction.
#check FiniteModuleRep.FreeAdjunction.action
#check FiniteModuleRep.FreeAdjunction.equiv
#check FiniteModuleRep.FreeAdjunction.adjunction
#check FiniteModuleRep.FreeAdjunction.unit
#check FiniteModuleRep.FreeAdjunction.counit
#check HopfIndicator.PivotalFree.double
#check HopfIndicator.PivotalFree.forget_value
#check HopfIndicator.PivotalFree.natural
#check HopfIndicator.PivotalFree.lifted
#check HopfIndicator.PivotalFree.generator
#check HopfIndicator.PivotalFree.value
#check HopfIndicator.PivotalFree.unit_value
#check HopfIndicator.PivotalFree.regularIso
#check HopfIndicator.PivotalFree.dominant
#check HopfIndicator.PivotalFree.ordinary
#check HopfIndicator.PivotalFree.rightIso
#check HopfIndicator.PivotalFree.formula
#check HopfIndicator.PivotalFree.necessary
#check QuantumPlane.integral_ne
#check QuantumPlane.integral_g
#check QuantumPlane.integral_mem
#check QuantumPlane.minus_one
#check QuantumPlane.obstruction
#check QuantumPlane.example_five
