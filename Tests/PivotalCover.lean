/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:36:50 +08:00
-/
module

import CatLib.FusionCategory.Indicators.TensorRotation
import CatLib.FusionCategory.Indicators.AdjointDrinfeld
import CatLib.TensorCategory.Center.FreeCoefficients
import CatLib.FusionCategory.Indicators.FreePeriod
import CatLib.TensorCategory.Pivotal.Cover.Composition
import CatLib.HopfAlgebra.Indicators.AdjointRotation
import CatLib.HopfAlgebra.Indicators.PivotalRegular
import CatLib.HopfAlgebra.Indicators.RegularDual
import CatLib.HopfAlgebra.Indicators.RegularTransport
import CatLib.HopfAlgebra.Indicators.AdjointFormula
import CatLib.HopfAlgebra.Indicators.GroupWinding
import CatLib.HopfAlgebra.QuantumPlane.Center
import CatLib.HopfAlgebra.QuantumPlane.Trace
import CatLib.HopfAlgebra.QuantumPlane.Integral

/-! # The pivotal cover and Frobenius-Schur indicators

Kenichi Shimizu, [arXiv:1309.4539v4](https://arxiv.org/abs/1309.4539v4).
-/

open CatLib FusionCenter PivotalPair

-- Section 3. Duality comparisons.
#print axioms Frobenius.PivotalTransport.doubleComparison
#print axioms comparison_natural
#print axioms rightMate
#print axioms rightMate_eq
#print axioms leftMate
#print axioms leftMate_eq

-- Theorems 4.2 and 4.3.
#print axioms PivotalPair
#print axioms PivotalPair.forget
#print axioms forgetMonoidal
#print axioms PivotalPair.rigid
#print axioms pivotal
#print axioms pivotal_dim
#print axioms Preserves
#print axioms Over.functor
#print axioms Over.forget_eq
#print axioms Over.preserves_iff
#print axioms liftOver
#print axioms universal

-- Functoriality on tensor functors, Corollary 4.7 and Theorem 4.10.
#print axioms PivotalPair.image
#print axioms PivotalPair.map
#print axioms map_preserves
#print axioms map_equivalence
#print axioms coinduce
#print axioms coinduceEquiv
#print axioms PivotalPair.liftRight
#print axioms induce
#print axioms induceEquiv
#print axioms PivotalPair.liftLeft

-- Definition 5.1 and formulas (5.1) to (5.3).
#print axioms rotate
#print axioms rotate_pairings
#print axioms step
#print axioms positive
#print axioms closure_dual
#print axioms indicator
#print axioms indicator_iso
#print axioms indicator_dual
#print axioms indicator_scale
#print axioms step_pivotal

-- Theorems 5.2, 5.3 and 5.6.
#print axioms rotate_map
#print axioms word_append
#print axioms step_map
#print axioms positive_map
#print axioms indicator_map
#print axioms traceInvariant
#print axioms independent
#print axioms traceInvariant_map

-- Section 6. Theorems 6.1 and 6.2.
#print axioms PivotalPair.adjoint
#print axioms finiteAdjoint
#print axioms coinduce_unit
#print axioms adjoint_pivotal
#print axioms forgetSquare
#print axioms adjointIso
#print axioms adjoint_indicator
#print axioms adjoint_period

-- Theorem 6.7 and Corollaries 6.9 and 6.10 on the adjoint object.
#print axioms rotate_with
#print axioms rotate_tensor
#print axioms rotate_move
#print axioms rotate_end
#print axioms block_step
#print axioms step_block
#print axioms full_turn
#print axioms iterLift
#print axioms iterLift_natural
#print axioms iterLift_tensor
#print axioms PivotalPair.Return
#print axioms Return.word_eq
#print axioms turns
#print axioms step_period
#print axioms Crosses.iterate
#print axioms Crosses.comm
#print axioms image_crosses
#print axioms adjoint_lift
#print axioms adjoint_power
#print axioms adjoint_order
#print axioms trace_mem_roots
#print axioms adjoint_periodic
#print axioms adjoint_mem_roots

-- Equation (6.11) in one variable and Theorem 6.8.
#print axioms actionEquiv
#print axioms actionEquiv_apply
#print axioms evaluate_turn
#print axioms oneEquiv
#print axioms step_single
#print axioms oneEquiv_step
#print axioms oneEquiv_pow
#print axioms adjoint_single
#print axioms finite_single

-- Equation (6.14) and the unconditional finite tensor category statements.
#print axioms Radford.cancelDual_nat
#print axioms Radford.cancelDual_tensor
#print axioms Radford.cancelDouble
#print axioms Radford.cancelDouble_tensor
#print axioms Radford.cancelPower
#print axioms Radford.doublePeriod
#print axioms Radford.period_of_distinguished
#print axioms Radford.exists_period
#print axioms Radford.periodDiff
#print axioms Radford.doubleDualOrder_pos
#print axioms Radford.doubleDualOrder_spec
#print axioms Radford.doubleDualOrder_dvd
#print axioms Radford.doubleDualOrder_dvd_twice
#print axioms Return.ofComparison
#print axioms leastReturn
#print axioms finite_period
#print axioms finite_periodic
#print axioms finite_mem_roots

-- Proposition 6.4, Equation (6.9), Proposition 6.6 and Theorem 6.7 via the right adjoint.
#print axioms centerDrinfeld_unit
#print axioms coinduce_drinfeld
#print axioms adjoint_drinfeld
#print axioms CentralEnd.Strands.families_app
#print axioms CentralEnd.Strands.coefficient_app
#print axioms CentralEnd.Strands.slideEquiv_app
#print axioms CentralEnd.Strands.extendEquiv
#print axioms CentralEnd.Strands.extendEquiv_app
#print axioms CentralEnd.Strands.Actions
#print axioms CentralEnd.Strands.appendAction
#print axioms CentralEnd.Strands.action
#print axioms CentralEnd.Strands.tensorEquiv
#print axioms CentralEnd.Strands.tensorEquiv_app
#print axioms crossing_square
#print axioms evaluation_square
#print axioms slide_square
#print axioms action_square
#print axioms tensor_turn
#print axioms tensorRotation
#print axioms tensorRotation_pow
#print axioms tensorRotation_full
#print axioms tensorRotation_period
#print axioms tensorRotation_trace
#print axioms finite_tensor_order

-- Proposition 6.5, the left adjoint construction of (6.10).
#print axioms HopfDouble.Universal.through_natural
#print axioms HopfDouble.Universal.strand_app
#print axioms HopfDouble.Universal.prependEquiv
#print axioms HopfDouble.Universal.cons
#print axioms HopfDouble.Universal.cons_app
#print axioms HopfDouble.Centralizer.coefficient_app
#print axioms HopfDouble.Centralizer.through_eq
#print axioms HopfDouble.Centralizer.coefficients
#print axioms HopfDouble.Centralizer.coefficients_cons
#print axioms HopfDouble.Centralizer.word
#print axioms HopfDouble.Centralizer.phi
#print axioms HopfDouble.Centralizer.phi_app
#print axioms HopfDouble.Centralizer.finite

-- Remark 4.11, Proposition 6.6 and Theorem 6.7 for the free central object.
#print axioms dualLift
#print axioms induceDual
#print axioms coinduceDual
#print axioms adjointUnitDual
#print axioms imageUnitDual
#print axioms appendPair
#print axioms appendPair_hom
#print axioms dualWord
#print axioms wordCap
#print axioms functional
#print axioms functional_apply
#print axioms barStep
#print axioms barStep_pow
#print axioms barStep_full
#print axioms HopfDouble.Centralizer.freePair
#print axioms HopfDouble.Centralizer.freeUnit
#print axioms HopfDouble.Centralizer.freeCrossing
#print axioms HopfDouble.Centralizer.coefficient_square
#print axioms HopfDouble.Centralizer.word_square
#print axioms HopfDouble.Centralizer.coefficients_square
#print axioms HopfDouble.Centralizer.phi_turn
#print axioms HopfDouble.Centralizer.rotation
#print axioms HopfDouble.Centralizer.rotation_pow
#print axioms HopfDouble.Centralizer.rotation_full
#print axioms HopfDouble.Centralizer.freeDual
#print axioms HopfDouble.Centralizer.invariants
#print axioms HopfDouble.Centralizer.rotation_invariants
#print axioms HopfDouble.Centralizer.rotation_trace
#print axioms HopfDouble.Centralizer.rotation_period
#print axioms HopfDouble.Centralizer.finite_order

-- Lemmas 3.1 and 3.2 and the two-dimensional functoriality of Theorem 4.6.
#print axioms PivotalPair.comparison_cell
#print axioms PivotalPair.double_cell
#print axioms PivotalPair.comparison_id
#print axioms PivotalPair.double_id
#print axioms PivotalPair.comparison_comp
#print axioms PivotalPair.double_comp
#print axioms PivotalPair.cell
#print axioms PivotalPair.cell_monoidal
#print axioms PivotalPair.cell_id
#print axioms PivotalPair.cell_comp
#print axioms PivotalPair.image_id
#print axioms PivotalPair.image_comp
#print axioms PivotalPair.mapId
#print axioms PivotalPair.mapComp
#print axioms PivotalPair.map_id
#print axioms PivotalPair.map_comp
#print axioms PivotalPair.mapId_app
#print axioms PivotalPair.mapComp_app
#print axioms PivotalPair.mapId_monoidal
#print axioms PivotalPair.mapComp_monoidal
#print axioms PivotalPair.cell_horizontal
#print axioms PivotalPair.cell_leftUnitor
#print axioms PivotalPair.cell_rightUnitor
#print axioms PivotalPair.cell_associator

-- Propositions 7.1–7.3. Hopf adjoint object and its winding traces.
#print axioms HopfIndicator.Adjoint.coordinates
#print axioms HopfIndicator.Adjoint.action
#print axioms HopfIndicator.Adjoint.coproduct
#print axioms HopfIndicator.Adjoint.contraction_comul
#print axioms HopfIndicator.Adjoint.pivotal
#print axioms HopfIndicator.Adjoint.pivotal_value
#print axioms HopfIndicator.Adjoint.pivotal_inverse
#print axioms FiniteModuleRep.invariants
#print axioms FiniteModuleRep.invariantEquiv
#print axioms FiniteModuleRep.rotate_tensor
#print axioms FiniteModuleRep.cyclicMap
#print axioms FiniteModuleRep.cyclic_step
#print axioms FiniteModuleRep.invariantRotation_apply
#print axioms FiniteModuleRep.trace_invariantRotation
#print axioms HopfIndicator.Adjoint.trace_rotation
#print axioms HopfIndicator.Adjoint.fixed_iff
#print axioms HopfIndicator.Adjoint.centerAntipode
#print axioms HopfIndicator.Adjoint.degreeOne
#print axioms HopfIndicator.Adjoint.degreeOne_step
#print axioms HopfIndicator.Adjoint.trace_center
#print axioms HopfIndicator.Adjoint.centerAntipode_pow
#print axioms HopfIndicator.Adjoint.periodic

-- Theorem 5.7. The regular pivotal object and the integer KMN indicators.
#print axioms HopfIndicator.integerPower
#print axioms HopfIndicator.integerPower_nat
#print axioms HopfIndicator.integerPower_succ
#print axioms HopfIndicator.integerPower_neg
#print axioms HopfIndicator.kmn
#print axioms HopfIndicator.kmn_succ
#print axioms HopfIndicator.kmn_zero
#print axioms HopfIndicator.kmn_integral
#print axioms HopfIndicator.integral_winding
#print axioms HopfIndicator.kmn_negative
#print axioms HopfIndicator.IntegralCoefficient.extract_injective
#print axioms HopfIndicator.IntegralCoefficient.dim_le
#print axioms HopfIndicator.IntegralCoefficient.cut_lift
#print axioms HopfIndicator.IntegralCoefficient.equiv
#print axioms HopfIndicator.IntegralCoefficient.remove
#print axioms HopfIndicator.close_trace
#print axioms HopfIndicator.append_close
#print axioms HopfIndicator.forward
#print axioms HopfIndicator.back_trace
#print axioms HopfIndicator.inverse_apply
#print axioms HopfIndicator.backward
#print axioms HopfIndicator.Regular.pair
#print axioms HopfIndicator.Regular.bidual_value
#print axioms HopfIndicator.Regular.regularCoeff
#print axioms HopfIndicator.Regular.dualCoeff
#print axioms HopfIndicator.Regular.positive_degree
#print axioms HopfIndicator.Regular.negative_degree
#print axioms HopfIndicator.Regular.zero_degree
#print axioms HopfIndicator.Regular.indicator_eq

-- Equations (5.8), (5.10) and (5.11), and Remark 5.8.
#print axioms HopfIndicator.Regular.square_integral
#print axioms HopfIndicator.Regular.minus_one_ne_zero
#print axioms HopfIndicator.Regular.psi_apply
#print axioms HopfIndicator.Regular.psi_bijective
#print axioms HopfIndicator.Regular.psi_action
#print axioms HopfIndicator.Regular.psi_pivotal
#print axioms HopfIndicator.Regular.dualIso
#print axioms HopfIndicator.Regular.first
#print axioms HopfIndicator.Regular.self_dual_iff

-- Proposition 5.10. The regular pivotal pair is preserved by tensor equivalences.
#print axioms PivotalPair.trace_image
#print axioms HopfIndicator.Regular.trace_detects
#print axioms HopfIndicator.Regular.recognize
#print axioms HopfIndicator.Regular.scalar_transport
#print axioms HopfIndicator.Regular.ordinary_trace
#print axioms HopfIndicator.Regular.canonical
#print axioms HopfIndicator.Regular.underlying
#print axioms HopfIndicator.Regular.canonical_pair
#print axioms HopfIndicator.Regular.transport

-- Theorem 7.4. The cycles of an integer shift and the character formula.
#print axioms HopfIndicator.Cyclic.order
#print axioms HopfIndicator.Cyclic.size
#print axioms HopfIndicator.Cyclic.slots
#print axioms HopfIndicator.Cyclic.slot_apply
#print axioms HopfIndicator.Cyclic.slot_shift
#print axioms HopfIndicator.Cyclic.cycle
#print axioms HopfIndicator.Cyclic.traces
#print axioms HopfIndicator.Cyclic.basis_pure
#print axioms HopfIndicator.Cyclic.coeff_pure
#print axioms HopfIndicator.Cyclic.cyclic_power
#print axioms HopfIndicator.Cyclic.act_pure
#print axioms HopfIndicator.Cyclic.act_delta
#print axioms HopfIndicator.Cyclic.cycles_pure
#print axioms HopfIndicator.Cyclic.unique
#print axioms HopfIndicator.Cyclic.cycles_delta
#print axioms HopfIndicator.Cyclic.period_power
#print axioms HopfIndicator.Cyclic.average_trace
#print axioms HopfIndicator.Cyclic.formula
#print axioms HopfIndicator.Adjoint.flipped
#print axioms HopfIndicator.Adjoint.trace_formula
#print axioms HopfIndicator.Adjoint.canonical
#print axioms HopfIndicator.Adjoint.character
#print axioms HopfIndicator.Adjoint.chiAd
#print axioms HopfIndicator.Adjoint.evaluation_pure
#print axioms HopfIndicator.Adjoint.evaluation_regular
#print axioms HopfIndicator.Adjoint.formula

-- Corollary 7.5. Group algebras over any field of nonmodular characteristic.
#print axioms HopfIndicator.GroupWinding.diagonal
#print axioms HopfIndicator.GroupWinding.conjugate
#print axioms HopfIndicator.GroupWinding.involutive
#print axioms HopfIndicator.GroupWinding.canonical
#print axioms HopfIndicator.GroupWinding.chi
#print axioms HopfIndicator.GroupWinding.component
#print axioms HopfIndicator.GroupWinding.formula

-- Section 7.3 and Lemma 7.7. Presentation, normal forms and the two center bases.
#print axioms QuantumPlane.Data
#print axioms QuantumPlane.phase_add
#print axioms QuantumPlane.phase_eq
#print axioms QuantumPlane.laws
#print axioms QuantumPlane.lift_gen
#print axioms QuantumPlane.hom_ext
#print axioms QuantumPlane.x_left
#print axioms QuantumPlane.y_left
#print axioms QuantumPlane.g_left
#print axioms QuantumPlane.x_right
#print axioms QuantumPlane.y_right
#print axioms QuantumPlane.g_right
#print axioms QuantumPlane.generator_induction
#print axioms QuantumPlane.span_normal
#print axioms QuantumPlane.Shifts.relations
#print axioms QuantumPlane.Shifts.vacuum
#print axioms QuantumPlane.Shifts.independent
#print axioms QuantumPlane.basis
#print axioms QuantumPlane.basis_apply
#print axioms QuantumPlane.support
#print axioms QuantumPlane.normal_mem
#print axioms QuantumPlane.centerOne
#print axioms QuantumPlane.centerOne_apply
#print axioms QuantumPlane.centerOther
#print axioms QuantumPlane.centerOther_apply
#print axioms QuantumPlane.finrank_centerOne
#print axioms QuantumPlane.finrank_centerOther

-- Theorem 7.6. Hopf structure, center trace and counterexample to part (a).
#print axioms QuantumPlane.Gaussian.lower
#print axioms QuantumPlane.Gaussian.vanish
#print axioms QuantumPlane.quantum_binomial
#print axioms QuantumPlane.add_pow_root
#print axioms QuantumPlane.phase_root
#print axioms QuantumPlane.delta_laws
#print axioms QuantumPlane.coproduct_torus
#print axioms QuantumPlane.augmentation_torus
#print axioms QuantumPlane.bialgebra
#print axioms QuantumPlane.comul_gen
#print axioms QuantumPlane.counit_gen
#print axioms QuantumPlane.opposite_laws
#print axioms QuantumPlane.antiHom_torus
#print axioms QuantumPlane.hopf
#print axioms QuantumPlane.antipode_gen
#print axioms QuantumPlane.antipode_torus
#print axioms QuantumPlane.square_x
#print axioms QuantumPlane.square_y
#print axioms QuantumPlane.square_mon
#print axioms QuantumPlane.phase_sum
#print axioms QuantumPlane.winding
#print axioms QuantumPlane.fixed_top
#print axioms QuantumPlane.spectrum
#print axioms QuantumPlane.traceOne
#print axioms QuantumPlane.traceOther
#print axioms QuantumPlane.indicatorOne
#print axioms QuantumPlane.indicatorOther
#print axioms QuantumPlane.printed_failure

-- Remark 5.9 and equation (1.5). Free and cofree pivotal objects, Frobenius obstruction.
#print axioms FiniteModuleRep.FreeAdjunction.action
#print axioms FiniteModuleRep.FreeAdjunction.equiv
#print axioms FiniteModuleRep.FreeAdjunction.adjunction
#print axioms FiniteModuleRep.FreeAdjunction.unit
#print axioms FiniteModuleRep.FreeAdjunction.counit
#print axioms HopfIndicator.PivotalFree.double
#print axioms HopfIndicator.PivotalFree.forget_value
#print axioms HopfIndicator.PivotalFree.natural
#print axioms HopfIndicator.PivotalFree.lifted
#print axioms HopfIndicator.PivotalFree.generator
#print axioms HopfIndicator.PivotalFree.value
#print axioms HopfIndicator.PivotalFree.unit_value
#print axioms HopfIndicator.PivotalFree.regularIso
#print axioms HopfIndicator.PivotalFree.dominant
#print axioms HopfIndicator.PivotalFree.ordinary
#print axioms HopfIndicator.PivotalFree.rightIso
#print axioms HopfIndicator.PivotalFree.formula
#print axioms HopfIndicator.PivotalFree.necessary
#print axioms QuantumPlane.integral_ne
#print axioms QuantumPlane.integral_g
#print axioms QuantumPlane.integral_mem
#print axioms QuantumPlane.minus_one
#print axioms QuantumPlane.obstruction
#print axioms QuantumPlane.example_five
