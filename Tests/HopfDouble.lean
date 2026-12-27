/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:04:35 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.Bimonad.Double
import CatLib.HopfAlgebra.DoubleCenter.CentralComparison
import CatLib.TensorCategory.Center.CentralMonad
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Words
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxCenter
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CenterProduct
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Antipodes
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CenterDuals
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Centralizable
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.LiftTensor
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.InverseCoefficients
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Right
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Modules
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.AlgebraDouble
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.BothSides
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.ScalarCoend
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.DoubleFormula
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Ordered

/-! # The double of a Hopf monad

Alain Bruguières and Alexis Virelizier,
[arXiv:0812.2443v2](https://arxiv.org/abs/0812.2443v2).
-/

open CatLib CatLib.Bimonad CatLib.HopfDouble

-- Sections 2 and 3. Rigidity and the right adjoint of a Hopf monad.
#print axioms Bimonad.hopf_iff
#print axioms rightAdjointEquiv
#print axioms adjointData
#print axioms hopf_of_adjunction
#print axioms comparisonMatrix
#print axioms comparisonBraided

-- Section 4. Beck's four identities.
#print axioms MonadAlgebras.Distributive
#print axioms MonadAlgebras.Lifting.distributive

-- Proposition 5.3. The coend and universal-family presentations.
#print axioms HopfDouble.Centralizer
#print axioms Universal.equiv
#print axioms Universal.iso
#print axioms Universal.tensor
#print axioms integrand
#print axioms Family.coeff
#print axioms Universal.isColimit
#print axioms universalOfColimit
#print axioms coend_iff
#print axioms ofCoends

-- Section 5, for Hopf monads. The relative center uses the forgetful functor.
#print axioms freeEquivalence
#print axioms relative
#print axioms relative_free
#print axioms Relative.cross
#print axioms Relative.crossing_tensor
#print axioms Relative.crossing_reverse
#print axioms Relative.reverse_crossing
#print axioms Relative.unit_crossing
#print axioms Relative.free
#print axioms Relative.counit_spec
#print axioms Relative.adjunction
#print axioms Relative.monad
#print axioms Relative.hopf
#print axioms Relative.delta_spec
#print axioms Relative.eta_spec
#print axioms Relative.equivalence
#print axioms Relative.over
#print axioms HopfDouble.Centralizer.adjunction
#print axioms HopfDouble.Centralizer.hopf
#print axioms HopfDouble.Centralizer.matrix
#print axioms HopfDouble.Centralizer.centerEquivalence
#print axioms HopfDouble.Centralizer.braided

-- Theorem 6.1. Both defining formulas for the distributive law.
#print axioms transpose_operator
#print axioms transfer_bijective
#print axioms preserve
#print axioms Relative.omega
#print axioms Relative.omega_spec
#print axioms omega_partial
#print axioms omega_coefficient
#print axioms Relative.exchange
#print axioms Relative.exchange_unit
#print axioms Relative.exchange_mul
#print axioms Relative.unit_linear
#print axioms Relative.mul_linear
#print axioms Relative.law
#print axioms Relative.invertible
#print axioms Relative.law_tensor
#print axioms Relative.law_one

-- Sections 6.2 and 6.3. Theorems 6.4, 6.5 and 6.9.
#print axioms Relative.doubleAdjunction
#print axioms Relative.double
#print axioms Relative.double_obj
#print axioms Relative.double_map
#print axioms Relative.double_unit
#print axioms Relative.double_mul
#print axioms Relative.double_hopf
#print axioms Relative.matrix
#print axioms matrix_formula
#print axioms Relative.centerEquivalence
#print axioms Relative.braided
#print axioms Relative.centerIsomorphism
#print axioms Relative.strict_unit
#print axioms Relative.strict_tensor
#print axioms Relative.over_base
#print axioms Relative.inverse_over
#print axioms Relative.recover_action
#print axioms Relative.recover_central
#print axioms crossing_formula
#print axioms Relative.lifted
#print axioms Relative.upstairs_action
#print axioms Relative.upstairs_mul
#print axioms Relative.upstairs_delta
#print axioms moduleCoend_universal
#print axioms moduleCoend_obj
#print axioms moduleCoend_action
#print axioms moduleCoend_exists
#print axioms fromCoends_hopf
#print axioms fromCoends_matrix
#print axioms fromCoends_isomorphism

-- Lemmas 5.2 and 5.4 for centralizable endofunctors.
#print axioms CatLib.HopfDouble.Centralizer.map
#print axioms CatLib.HopfDouble.Centralizer.natural
#print axioms CatLib.HopfDouble.Centralizer.part_nat
#print axioms CatLib.HopfDouble.Centralizer.map_unique
#print axioms CatLib.HopfDouble.Centralizer.functor
#print axioms CatLib.HopfDouble.Centralizer.comparison
#print axioms CatLib.HopfDouble.Centralizer.comparison_spec
#print axioms CatLib.HopfDouble.Centralizer.comparison_unique
#print axioms CatLib.HopfDouble.Centralizer.tensor_ext
#print axioms CatLib.HopfDouble.Centralizer.peel
#print axioms CatLib.HopfDouble.Centralizer.peel_spec
#print axioms CatLib.HopfDouble.Centralizer.attach
#print axioms CatLib.HopfDouble.Centralizer.peel_attach
#print axioms CatLib.HopfDouble.Centralizer.attach_peel
#print axioms CatLib.HopfDouble.Centralizer.step
#print axioms CatLib.HopfDouble.Centralizer.Word
#print axioms CatLib.HopfDouble.Centralizer.empty
#print axioms CatLib.HopfDouble.Centralizer.cons
#print axioms CatLib.HopfDouble.Centralizer.power
#print axioms CatLib.HopfDouble.Centralizer.words
#print axioms CatLib.HopfDouble.Centralizer.Word.factor
#print axioms CatLib.HopfDouble.Centralizer.factorization

-- Theorem 5.6(a), Lemmas 5.17–18 and Theorem 5.12 for opmonoidal endofunctors.
#print axioms CatLib.HopfDouble.Centralizer.split
#print axioms CatLib.HopfDouble.Centralizer.crossing
#print axioms CatLib.HopfDouble.Centralizer.cross
#print axioms CatLib.HopfDouble.Centralizer.freeFamily
#print axioms CatLib.HopfDouble.Centralizer.triple
#print axioms CatLib.HopfDouble.Centralizer.crossing_tensor
#print axioms CatLib.HopfDouble.Centralizer.unit
#print axioms CatLib.HopfDouble.Centralizer.unit_natural
#print axioms CatLib.HopfDouble.Centralizer.crossing_unit
#print axioms CatLib.HopfDouble.Centralizer.unit_crossing
#print axioms CatLib.HopfDouble.Centralizer.map_crossing
#print axioms CatLib.HopfDouble.Centralizer.mul
#print axioms CatLib.HopfDouble.Centralizer.mul_spec
#print axioms CatLib.HopfDouble.Centralizer.mul_natural
#print axioms CatLib.HopfDouble.Centralizer.mul_unit
#print axioms CatLib.HopfDouble.Centralizer.mul_map_unit
#print axioms CatLib.HopfDouble.Centralizer.TensorLaw
#print axioms CatLib.HopfDouble.Centralizer.action_tensor_iff
#print axioms CatLib.HopfDouble.Centralizer.mul_assoc
#print axioms CatLib.HopfDouble.Centralizer.oplaxMonad
#print axioms CatLib.HopfDouble.Centralizer.UnitLaw
#print axioms CatLib.HopfDouble.Centralizer.Object
#print axioms CatLib.HopfDouble.Centralizer.Object.forget
#print axioms CatLib.HopfDouble.Centralizer.action_unit_iff
#print axioms CatLib.HopfDouble.Centralizer.comm_iff
#print axioms CatLib.HopfDouble.Centralizer.toCenter
#print axioms CatLib.HopfDouble.Centralizer.toCenter_bijective
#print axioms CatLib.HopfDouble.Centralizer.centerIso
#print axioms CatLib.HopfDouble.Centralizer.over
#print axioms CatLib.HopfDouble.Centralizer.inverse_over

-- Theorem 5.6(b)–(c), Proposition 5.9 and tensor compatibility in Theorem 5.12.
#print axioms CatLib.HopfDouble.Centralizer.stack
#print axioms CatLib.HopfDouble.Centralizer.emptyPass
#print axioms CatLib.HopfDouble.Centralizer.stack_natural
#print axioms CatLib.HopfDouble.Centralizer.stack_post
#print axioms CatLib.HopfDouble.Centralizer.stack_left
#print axioms CatLib.HopfDouble.Centralizer.stack_right
#print axioms CatLib.HopfDouble.Centralizer.stack_assoc
#print axioms CatLib.HopfDouble.Centralizer.counit
#print axioms CatLib.HopfDouble.Centralizer.delta
#print axioms CatLib.HopfDouble.Centralizer.counit_spec
#print axioms CatLib.HopfDouble.Centralizer.delta_spec
#print axioms CatLib.HopfDouble.Centralizer.delta_natural
#print axioms CatLib.HopfDouble.Centralizer.delta_post
#print axioms CatLib.HopfDouble.Centralizer.delta_assoc
#print axioms CatLib.HopfDouble.Centralizer.delta_left
#print axioms CatLib.HopfDouble.Centralizer.delta_right
#print axioms CatLib.HopfDouble.Centralizer.comonoidal
#print axioms CatLib.HopfDouble.Centralizer.horizontal
#print axioms CatLib.HopfDouble.Centralizer.vertical
#print axioms CatLib.HopfDouble.Centralizer.interchange
#print axioms CatLib.HopfDouble.Centralizer.horizontal_slide
#print axioms CatLib.HopfDouble.Centralizer.vertical_close
#print axioms CatLib.HopfDouble.Centralizer.Binary
#print axioms CatLib.HopfDouble.Centralizer.stack_horizontal
#print axioms CatLib.HopfDouble.Centralizer.lift_binary
#print axioms CatLib.HopfDouble.Centralizer.stack_binary
#print axioms CatLib.HopfDouble.Centralizer.binary_iff
#print axioms CatLib.HopfDouble.Centralizer.close_stack
#print axioms CatLib.HopfDouble.Centralizer.empty_binary
#print axioms CatLib.HopfDouble.Centralizer.close_empty
#print axioms CatLib.HopfDouble.Centralizer.unit_delta
#print axioms CatLib.HopfDouble.Centralizer.unit_counit
#print axioms CatLib.HopfDouble.Centralizer.part_binary
#print axioms CatLib.HopfDouble.Centralizer.desc_binary
#print axioms CatLib.HopfDouble.Centralizer.mul_delta
#print axioms CatLib.HopfDouble.Centralizer.mul_counit
#print axioms CatLib.HopfDouble.Centralizer.bimonad
#print axioms CatLib.HopfDouble.Centralizer.Object.product
#print axioms CatLib.HopfDouble.Centralizer.Object.one
#print axioms CatLib.HopfDouble.Centralizer.Object.monoidal
#print axioms CatLib.HopfDouble.Centralizer.Object.forgetMonoidal
#print axioms CatLib.HopfDouble.Centralizer.comparisonMonoidal
#print axioms CatLib.HopfDouble.Centralizer.strict_unit
#print axioms CatLib.HopfDouble.Centralizer.strict_tensor

-- Proposition 5.9 and Theorem 5.6(d). The names R and L refer to the dual in Mathlib.
#print axioms CatLib.HopfDouble.Centralizer.Along
#print axioms CatLib.HopfDouble.Centralizer.Across
#print axioms CatLib.HopfDouble.Centralizer.turn_right
#print axioms CatLib.HopfDouble.Centralizer.turn_left
#print axioms CatLib.HopfDouble.Centralizer.Along.isIso
#print axioms CatLib.HopfDouble.Centralizer.left_right
#print axioms CatLib.HopfDouble.Centralizer.right_left
#print axioms CatLib.HopfDouble.Centralizer.tensorPairing_leftMate
#print axioms CatLib.HopfDouble.Centralizer.turnR
#print axioms CatLib.HopfDouble.Centralizer.turnL
#print axioms CatLib.HopfDouble.Centralizer.turnR_post
#print axioms CatLib.HopfDouble.Centralizer.turnR_pre
#print axioms CatLib.HopfDouble.Centralizer.turnL_post
#print axioms CatLib.HopfDouble.Centralizer.turnL_pre
#print axioms CatLib.HopfDouble.Centralizer.turnR_input
#print axioms CatLib.HopfDouble.Centralizer.turnL_input
#print axioms CatLib.HopfDouble.Centralizer.restrict_tensor
#print axioms CatLib.HopfDouble.Centralizer.restrict_unit
#print axioms CatLib.HopfDouble.Centralizer.along
#print axioms CatLib.HopfDouble.Centralizer.restrict_stack
#print axioms CatLib.HopfDouble.Centralizer.pre_free
#print axioms CatLib.HopfDouble.Centralizer.pass_comm
#print axioms CatLib.HopfDouble.Centralizer.across_compatible
#print axioms CatLib.HopfDouble.Centralizer.dualR
#print axioms CatLib.HopfDouble.Centralizer.dualR_free
#print axioms CatLib.HopfDouble.Centralizer.acrossR
#print axioms CatLib.HopfDouble.Centralizer.dualL
#print axioms CatLib.HopfDouble.Centralizer.dualL_free
#print axioms CatLib.HopfDouble.Centralizer.acrossL
#print axioms CatLib.HopfDouble.Centralizer.compatibleR
#print axioms CatLib.HopfDouble.Centralizer.compatibleL
#print axioms CatLib.HopfDouble.Centralizer.antipodeR
#print axioms CatLib.HopfDouble.Centralizer.antipodeL
#print axioms CatLib.HopfDouble.Centralizer.antipodeR_spec
#print axioms CatLib.HopfDouble.Centralizer.antipodeL_spec

-- Proposition 5.9 without centralizability.
#print axioms CatLib.HopfDouble.Centralizer.Across.right_unique
#print axioms CatLib.HopfDouble.Centralizer.Across.left_unique
#print axioms CatLib.HopfDouble.Centralizer.Across.tensor
#print axioms CatLib.HopfDouble.Centralizer.unit_of_restrict
#print axioms CatLib.HopfDouble.Centralizer.tensor_of_restrict
#print axioms CatLib.HopfDouble.Centralizer.Matches.right
#print axioms CatLib.HopfDouble.Centralizer.Matches.left
#print axioms CatLib.HopfDouble.Centralizer.Matches.pairing
#print axioms CatLib.HopfDouble.Centralizer.dualR_restrict
#print axioms CatLib.HopfDouble.Centralizer.dualL_restrict
#print axioms CatLib.HopfDouble.Centralizer.acrossR_all
#print axioms CatLib.HopfDouble.Centralizer.acrossL_all
#print axioms CatLib.HopfDouble.Centralizer.Object.rightDual
#print axioms CatLib.HopfDouble.Centralizer.Object.pairingR
#print axioms CatLib.HopfDouble.Centralizer.Object.rightRigid
#print axioms CatLib.HopfDouble.Centralizer.Object.leftDual
#print axioms CatLib.HopfDouble.Centralizer.Object.pairingL
#print axioms CatLib.HopfDouble.Centralizer.Object.leftRigid
#print axioms CatLib.HopfDouble.Centralizer.Object.rigid

-- Proposition 7.1, Corollary 7.3 and Theorem 7.4(a).
#print axioms CatLib.HopfDouble.Pair.cross
#print axioms CatLib.HopfDouble.Pair.equivalence
#print axioms CatLib.HopfDouble.Pair.base
#print axioms CatLib.HopfDouble.Pair.fromBase
#print axioms CatLib.HopfDouble.Pair.base_free
#print axioms CatLib.HopfDouble.Pair.push
#print axioms CatLib.HopfDouble.Pair.transfer_family
#print axioms CatLib.HopfDouble.Pair.preserve
#print axioms CatLib.HopfDouble.Pair.structureMap
#print axioms CatLib.HopfDouble.Pair.structureMap_spec
#print axioms CatLib.HopfDouble.Pair.structureMap_unique
#print axioms CatLib.HopfDouble.Pair.moduleObj
#print axioms CatLib.HopfDouble.Pair.modulePart
#print axioms CatLib.HopfDouble.Pair.moduleDesc
#print axioms CatLib.HopfDouble.Pair.lift
#print axioms CatLib.HopfDouble.Pair.lower_bijective
#print axioms CatLib.HopfDouble.Pair.lower_family
#print axioms CatLib.HopfDouble.Pair.forget
#print axioms CatLib.HopfDouble.Pair.upper
#print axioms CatLib.HopfDouble.Pair.lowerUniversal
#print axioms CatLib.HopfDouble.Pair.centralizable_at
#print axioms CatLib.HopfDouble.Pair.centralizable
#print axioms CatLib.HopfDouble.Pair.upper_formula
#print axioms CatLib.HopfDouble.Pair.unique_action
#print axioms CatLib.HopfDouble.Pair.lifted
#print axioms CatLib.HopfDouble.Pair.lifted_free
#print axioms CatLib.HopfDouble.Pair.lifted_map

-- Theorem 7.4(b)–(c).
#print axioms CatLib.HopfDouble.Pair.cross_eta
#print axioms CatLib.HopfDouble.Pair.cross_delta
#print axioms CatLib.HopfDouble.Pair.lifted_unit
#print axioms CatLib.HopfDouble.Pair.lifted_free_tensor
#print axioms CatLib.HopfDouble.Pair.lifted_crossing
#print axioms CatLib.HopfDouble.Pair.lifted_mul
#print axioms CatLib.HopfDouble.Pair.product_unit
#print axioms CatLib.HopfDouble.Pair.product_mul
#print axioms CatLib.HopfDouble.Pair.lifted_counit
#print axioms CatLib.HopfDouble.Pair.stack_free
#print axioms CatLib.HopfDouble.Pair.lifted_delta

-- Section 7.3, Proposition 7.5 and Theorem 7.6.
#print axioms CatLib.MonadAlgebras.Lifting.Action.recover
#print axioms CatLib.MonadAlgebras.Lifting.Action.unique
#print axioms CatLib.StrictMonoidal.inverse
#print axioms CatLib.HopfDouble.Centralizer.preserves
#print axioms CatLib.HopfDouble.Centralizer.strict
#print axioms CatLib.HopfDouble.Pair.actions
#print axioms CatLib.HopfDouble.Pair.omega
#print axioms CatLib.HopfDouble.Pair.omega_spec
#print axioms CatLib.HopfDouble.Pair.cell_eq
#print axioms CatLib.HopfDouble.Pair.exchange
#print axioms CatLib.HopfDouble.Pair.recover
#print axioms CatLib.HopfDouble.Pair.law
#print axioms CatLib.HopfDouble.Pair.law_iso
#print axioms CatLib.HopfDouble.Pair.double
#print axioms CatLib.HopfDouble.Pair.double_unit
#print axioms CatLib.HopfDouble.Pair.double_mul
#print axioms CatLib.HopfDouble.Pair.cross_tensor
#print axioms CatLib.HopfDouble.Pair.cross_one
#print axioms CatLib.HopfDouble.Pair.bimonad
#print axioms CatLib.HopfDouble.Pair.law_one
#print axioms CatLib.HopfDouble.Pair.law_tensor
#print axioms CatLib.HopfDouble.Pair.double_left
#print axioms CatLib.HopfDouble.Pair.double_right
#print axioms CatLib.HopfDouble.Pair.double_hopf
#print axioms CatLib.HopfDouble.Pair.comparison
#print axioms CatLib.HopfDouble.Pair.comparison_iso
#print axioms CatLib.HopfDouble.Pair.iso
#print axioms CatLib.HopfDouble.Pair.over
#print axioms CatLib.HopfDouble.Pair.comparison_center
#print axioms CatLib.HopfDouble.Pair.comparison_action
#print axioms CatLib.HopfDouble.Pair.recover_action
#print axioms CatLib.HopfDouble.Pair.recover_central
#print axioms CatLib.HopfDouble.Pair.recover_crossing
#print axioms CatLib.HopfDouble.Pair.comparison_strict
#print axioms CatLib.HopfDouble.Pair.strict

-- Proposition 7.8 and Remark 7.9.
#print axioms CatLib.HopfDouble.Pair.omega_partial
#print axioms CatLib.HopfDouble.Pair.omega_coefficient
#print axioms CatLib.HopfDouble.Pair.seed_fusion
#print axioms CatLib.HopfDouble.Pair.inv_fusion
#print axioms CatLib.HopfDouble.Pair.E
#print axioms CatLib.HopfDouble.Pair.inverse_coefficient
#print axioms CatLib.HopfDouble.Pair.coefficient_ext
#print axioms CatLib.HopfDouble.Pair.mapped_coefficient_ext
#print axioms CatLib.HopfDouble.Pair.omega_id

-- Theorem 8.4 and the coend coalgebra in §8.2.
#print axioms CatLib.HopfDouble.Braided.centralizable_iff
#print axioms CatLib.HopfDouble.Braided.left_part
#print axioms CatLib.HopfDouble.Braided.left_map
#print axioms CatLib.HopfDouble.Braided.right_part
#print axioms CatLib.HopfDouble.Braided.right_map
#print axioms CatLib.HopfDouble.Braided.aug
#print axioms CatLib.HopfDouble.Braided.aug_u
#print axioms CatLib.HopfDouble.Braided.aug_v
#print axioms CatLib.HopfDouble.Braided.compatible
#print axioms CatLib.HopfDouble.Braided.regular
#print axioms CatLib.HopfDouble.Braided.algebra
#print axioms CatLib.HopfDouble.Braided.standard
#print axioms CatLib.HopfDouble.Braided.represented
#print axioms CatLib.HopfDouble.Braided.left_formula
#print axioms CatLib.HopfDouble.Braided.algebra_hopf
#print axioms CatLib.HopfDouble.Braided.hopf
#print axioms CatLib.HopfDouble.Braided.mirror_crossing
#print axioms CatLib.HopfDouble.Braided.rightRepresentation
#print axioms CatLib.HopfDouble.Braided.right_formula
#print axioms CatLib.HopfDouble.Braided.right_standard
#print axioms CatLib.HopfDouble.Braided.coendBialgebra
#print axioms CatLib.HopfDouble.Braided.opposite_product
#print axioms CatLib.HopfDouble.Braided.right_functor
#print axioms CatLib.HopfDouble.Braided.right_unit
#print axioms CatLib.HopfDouble.Braided.right_mul
#print axioms CatLib.HopfDouble.Braided.right_delta
#print axioms CatLib.HopfDouble.Braided.right_counit
#print axioms CatLib.HopfDouble.Braided.same_coalgebra
#print axioms CatLib.HopfDouble.Braided.coend_counit
#print axioms CatLib.HopfDouble.Braided.coend_delta
#print axioms CatLib.HopfDouble.Braided.coend_hopf

-- Sections 8.2 and 8.5.
#print axioms CatLib.Bimonad.RightAlgebra.action_functor
#print axioms CatLib.Bimonad.RightAlgebra.action_unit
#print axioms CatLib.Bimonad.RightAlgebra.action_mul
#print axioms CatLib.Bimonad.RightAlgebra.action_tensor
#print axioms CatLib.Bimonad.RightAlgebra.action_mirror
#print axioms CatLib.Bimonad.RightAlgebra.fusion
#print axioms CatLib.Bimonad.Comparison.strict
#print axioms CatLib.HopfDouble.Braided.coend_unit
#print axioms CatLib.HopfDouble.Braided.coend_mul
#print axioms CatLib.HopfDouble.Braided.tensorCoend
#print axioms CatLib.HopfDouble.Braided.tensor_coaction
#print axioms CatLib.HopfDouble.Braided.tensor_coefficient
#print axioms CatLib.HopfDouble.Braided.tensorCentralizer
#print axioms CatLib.HopfDouble.Braided.tensor_family
#print axioms CatLib.HopfDouble.Braided.compareAction
#print axioms CatLib.HopfDouble.Braided.modules
#print axioms CatLib.HopfDouble.Braided.modules_iso
#print axioms CatLib.HopfDouble.Braided.modules_strict
#print axioms CatLib.HopfDouble.Braided.modules_over
#print axioms CatLib.HopfDouble.Braided.modules_formula
#print axioms CatLib.HopfDouble.Braided.centralizerObject
#print axioms CatLib.HopfDouble.Braided.centralizer_coaction
#print axioms CatLib.HopfDouble.Braided.tensor_hopf

-- Theorem 8.13, the right module comparison.
#print axioms CatLib.Bimonad.RightAlgebra.action_central
#print axioms CatLib.Bimonad.Augmented.Central.mirror
#print axioms CatLib.Bimonad.Augmented.Central.sectionObj
#print axioms CatLib.Bimonad.Augmented.Central.augmentation
#print axioms CatLib.Bimonad.Augmented.Central.double_central
#print axioms CatLib.Bimonad.Augmented.Central.double_regular
#print axioms CatLib.Bimonad.Augmented.Central.hopf
#print axioms CatLib.Bimonad.Augmented.Central.comparison
#print axioms CatLib.Bimonad.Augmented.Central.iso
#print axioms CatLib.Bimonad.Augmented.Central.over
#print axioms CatLib.Bimonad.Augmented.Central.matrix
#print axioms CatLib.Bimonad.Augmented.Central.braided
#print axioms CatLib.HopfDouble.Braided.Double.rigidity
#print axioms CatLib.HopfDouble.Braided.Double.objectIso
#print axioms CatLib.HopfDouble.Braided.Double.algebra
#print axioms CatLib.HopfDouble.Braided.Double.invertible
#print axioms CatLib.HopfDouble.Braided.Double.modules_eq
#print axioms CatLib.HopfDouble.Braided.Double.iso
#print axioms CatLib.HopfDouble.Braided.Double.matrix
#print axioms CatLib.HopfDouble.Braided.Double.braided
#print axioms CatLib.HopfDouble.Braided.Double.over

-- Antipode switch, Remarks 8.9–8.10 and the remaining braided isomorphisms of Theorem 8.13.
#print axioms CatLib.FusionCenter.map_isIso
#print axioms CatLib.CenterOpposite.iso
#print axioms CatLib.Bimonad.Switch.turn
#print axioms CatLib.Bimonad.Switch.natural
#print axioms CatLib.Bimonad.Switch.unit
#print axioms CatLib.Bimonad.Switch.mul
#print axioms CatLib.Bimonad.Switch.swap
#print axioms CatLib.Bimonad.Switch.functor
#print axioms CatLib.Bimonad.Switch.iso
#print axioms CatLib.Bimonad.Switch.interchange
#print axioms CatLib.Bimonad.Switch.shuffle
#print axioms CatLib.Bimonad.Switch.tensor
#print axioms CatLib.Bimonad.Switch.tensorIso
#print axioms CatLib.Bimonad.Switch.oneIso
#print axioms CatLib.Bimonad.Switch.monoidal
#print axioms CatLib.Bimonad.Switch.centerIso
#print axioms CatLib.Bimonad.Switch.center_braided
#print axioms CatLib.Bimonad.Switch.rightCenterIso
#print axioms CatLib.Bimonad.Switch.leftBraiding
#print axioms CatLib.Bimonad.Switch.braided
#print axioms CatLib.Bimonad.Switch.directIso
#print axioms CatLib.Bimonad.Switch.direct_braided
#print axioms CatLib.HopfDouble.Braided.Double.presentation
#print axioms CatLib.HopfDouble.Braided.Double.rightBraiding
#print axioms CatLib.HopfDouble.Braided.Double.leftBraiding
#print axioms CatLib.HopfDouble.Braided.Double.leftIso
#print axioms CatLib.HopfDouble.Braided.Double.left_braided
#print axioms CatLib.HopfDouble.Braided.Double.mirrored
#print axioms CatLib.HopfDouble.Braided.Double.mirrored_braided
#print axioms CatLib.HopfDouble.Braided.Double.rightCenter
#print axioms CatLib.HopfDouble.Braided.Double.rightCenter_braided

-- Sections 9.1–9.3 over a commutative ring.
#print axioms CatLib.ScalarGenerators.reconstruction
#print axioms CatLib.ScalarGenerators.ext
#print axioms CatLib.ScalarGenerators.extend
#print axioms CatLib.ScalarGenerators.extend_app
#print axioms CatLib.HopfDouble.ScalarSum.universal
#print axioms CatLib.HopfDouble.ScalarSum.coeff
#print axioms CatLib.HopfDouble.ScalarSum.formula
#print axioms CatLib.HopfDouble.ScalarSum.expansion
#print axioms CatLib.HopfDouble.scalarCentralizer
#print axioms CatLib.HopfDouble.Centralizer.additive
#print axioms CatLib.HopfDouble.Centralizer.linear
#print axioms CatLib.HopfDouble.ScalarSum.omega
#print axioms CatLib.HopfDouble.ScalarSum.matrix
#print axioms CatLib.HopfDouble.ScalarSum.induction
#print axioms CatLib.HopfDouble.ScalarSum.linear_map
#print axioms CatLib.HopfDouble.ScalarSum.additive
#print axioms CatLib.HopfDouble.ScalarSum.linear
#print axioms CatLib.HopfDouble.ScalarSum.rigid
#print axioms CatLib.HopfDouble.ScalarSum.centerCoend
#print axioms CatLib.HopfDouble.ScalarSum.coend_action
#print axioms CatLib.HopfDouble.ScalarSum.coend_universal
#print axioms CatLib.HopfDouble.ScalarSum.coend_object
#print axioms CatLib.HopfDouble.ScalarSum.dualSum
#print axioms CatLib.HopfDouble.ScalarSum.four
#print axioms CatLib.HopfDouble.ScalarSum.decomposition
#print axioms CatLib.HopfDouble.identity_fusion
#print axioms CatLib.HopfDouble.Braided.ordinaryHopf
#print axioms CatLib.HopfDouble.Braided.ordinary_invertible
#print axioms CatLib.HopfDouble.Braided.ordinary_structure
#print axioms CatLib.HopfDouble.Braided.based_unit
#print axioms CatLib.HopfDouble.Braided.onCoend
#print axioms CatLib.HopfDouble.Braided.onCoend_invertible
#print axioms CatLib.HopfDouble.Universal.along
#print axioms CatLib.HopfDouble.Universal.translate
#print axioms CatLib.HopfDouble.Universal.translate_post
#print axioms CatLib.HopfDouble.Universal.transport
#print axioms CatLib.HopfDouble.Universal.transportIso
#print axioms CatLib.HopfDouble.Universal.transport_app
#print axioms CatLib.HopfDouble.ScalarSum.moduleHopf
#print axioms CatLib.HopfDouble.ScalarSum.inCenter
#print axioms CatLib.HopfDouble.ScalarSum.comparisonIso
#print axioms CatLib.HopfDouble.ScalarSum.underlying
#print axioms CatLib.HopfDouble.ScalarSum.inCenter_universal
#print axioms CatLib.HopfDouble.ScalarSum.centerHopf
#print axioms CatLib.HopfDouble.ScalarSum.center_invertible

-- Section 8.6 and the explicit coend R-matrix of the double in Section 8.8.
#print axioms CatLib.HopfDouble.Braided.Coefficient.coaction
#print axioms CatLib.HopfDouble.Braided.Coefficient.two_part
#print axioms CatLib.HopfDouble.Braided.Coefficient.square
#print axioms CatLib.HopfDouble.Braided.Coefficient.straight
#print axioms CatLib.HopfDouble.Braided.Coefficient.encode
#print axioms CatLib.HopfDouble.Braided.Coefficient.decode
#print axioms CatLib.HopfDouble.Braided.Coefficient.formula
#print axioms CatLib.HopfDouble.Braided.Coefficient.unique
#print axioms CatLib.HopfDouble.Braided.Coefficient.matrix
#print axioms CatLib.HopfDouble.Braided.Coefficient.right_crossing
#print axioms CatLib.HopfDouble.Braided.Coefficient.reverse_input
#print axioms CatLib.HopfDouble.Braided.Coefficient.left_crossing
#print axioms CatLib.HopfDouble.Braided.Coefficient.counit
#print axioms CatLib.HopfDouble.Braided.Coefficient.counit_spec
#print axioms CatLib.HopfDouble.Braided.Coefficient.discard
#print axioms CatLib.HopfDouble.Braided.Coefficient.reduce
#print axioms CatLib.Bimonad.Comparison.pullBraiding
#print axioms CatLib.Bimonad.Comparison.pull_braided
#print axioms CatLib.Bimonad.Comparison.pull_crossing
#print axioms CatLib.Bimonad.Comparison.pull_matrix
#print axioms CatLib.Bimonad.transported_eq
#print axioms CatLib.Bimonad.Augmented.Central.arrow
#print axioms CatLib.Bimonad.Augmented.Central.comparison_eq
#print axioms CatLib.Bimonad.Augmented.Central.first
#print axioms CatLib.Bimonad.Augmented.Central.comparison_part
#print axioms CatLib.Bimonad.Augmented.Central.matrix_transfer
#print axioms CatLib.HopfDouble.Braided.Insert.place
#print axioms CatLib.HopfDouble.Braided.Insert.tensor
#print axioms CatLib.HopfDouble.Braided.Insert.comparison
#print axioms CatLib.HopfDouble.Braided.Insert.unit_formula
#print axioms CatLib.HopfDouble.Braided.Insert.free
#print axioms CatLib.HopfDouble.Braided.Insert.first_spec
#print axioms CatLib.HopfDouble.Braided.Insert.second_spec
#print axioms CatLib.HopfDouble.Braided.Insert.matrix
#print axioms CatLib.HopfDouble.Braided.Double.create
#print axioms CatLib.HopfDouble.Braided.Double.coefficient
#print axioms CatLib.HopfDouble.Braided.Double.coefficient_app
#print axioms CatLib.HopfDouble.Braided.Double.encoded
#print axioms CatLib.HopfDouble.Braided.Double.dualCounit
#print axioms CatLib.HopfDouble.Braided.Double.coendUnit
#print axioms CatLib.HopfDouble.Braided.Double.unit_formula
#print axioms CatLib.HopfDouble.Braided.Double.first_formula
#print axioms CatLib.HopfDouble.Braided.Double.second_formula
#print axioms CatLib.HopfDouble.Braided.Double.diagram

-- The two products, Section 8.7 and the lifted action of Remark 8.11.
#print axioms CatLib.HopfDouble.Relative.product_forward
#print axioms CatLib.HopfDouble.Relative.product_reverse
#print axioms CatLib.HopfDouble.Relative.transport_product
#print axioms CatLib.HopfDouble.Braided.Insert.compare
#print axioms CatLib.HopfDouble.Braided.Insert.forward_product
#print axioms CatLib.HopfDouble.Braided.Insert.omega
#print axioms CatLib.HopfDouble.Braided.Insert.component
#print axioms CatLib.HopfDouble.Braided.Insert.invertible
#print axioms CatLib.HopfDouble.Braided.Insert.inverse
#print axioms CatLib.HopfDouble.Braided.Insert.lifted
#print axioms CatLib.HopfDouble.Braided.Insert.unit_action
#print axioms CatLib.HopfDouble.Braided.Insert.coend

-- Central coends, including the change of bracketing on their legs.
#print axioms CategoryTheory.Limits.Cowedge.isColimitPrecomp
#print axioms CategoryTheory.ConjCoend.ofUniversal
#print axioms CategoryTheory.ConjCoend.toUniversal
#print axioms CategoryTheory.Centralizer.Structure.matrix
#print axioms CategoryTheory.Centralizer.Structure.normalized
#print axioms HopfDouble.centralizer_iff
#print axioms HopfDouble.universalRex
#print axioms HopfDouble.Centralizer.central_bimonad_eq
#print axioms HopfDouble.Centralizer.centralAction_spec
#print axioms HopfDouble.Centralizer.central_quasitriangular
#print axioms HopfDouble.finiteCenter
#print axioms HopfDouble.finiteDouble
#print axioms HopfDouble.finiteModuleCoend
#print axioms Hopf.FDRep.inductionComparison_forget
#print axioms Hopf.FDRep.inductionComparison_strict
#print axioms CatLib.QuantumDouble.exists_identityCentralizer
#print axioms CatLib.QuantumDouble.central_iso_induction
#print axioms Hopf.FDRep.inductionMonad_fusion
#print axioms Hopf.FDRep.inductionMatrix_normalized
#print axioms Hopf.FDRep.algebraBraidingIso_hom
#print axioms Hopf.DrinfeldDouble.centralHopfMonad_iso_doubleMonad_proved
