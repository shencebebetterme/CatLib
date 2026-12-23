/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:04:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Words
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxCenter
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CenterProduct
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Antipodes
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CenterDuals
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Centralizable
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.LiftTensor
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.InverseCoefficients
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Right
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Modules
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.AlgebraDouble
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.BothSides
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.ScalarCoend
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.DoubleFormula
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Ordered

/-! # The double of a Hopf monad

Alain Bruguières and Alexis Virelizier,
[arXiv:0812.2443v2](https://arxiv.org/abs/0812.2443v2).
-/

open CatLib CatLib.Bimonad CatLib.HopfDouble

-- Sections 2 and 3. Rigidity and the right adjoint of a Hopf monad.
#check Bimonad.hopf_iff
#check rightAdjointEquiv
#check adjointData
#check hopf_of_adjunction
#check comparisonMatrix
#check comparisonBraided

-- Section 4. Beck's four identities.
#check MonadAlgebras.Distributive
#check MonadAlgebras.Lifting.distributive

-- Proposition 5.3. The coend and universal-family presentations.
#check HopfDouble.Centralizer
#check Universal.equiv
#check Universal.iso
#check Universal.tensor
#check integrand
#check Family.coeff
#check Universal.isColimit
#check universalOfColimit
#check coend_iff
#check ofCoends

-- Section 5, for Hopf monads. The relative center uses the forgetful functor.
#check freeEquivalence
#check relative
#check relative_free
#check Relative.cross
#check Relative.crossing_tensor
#check Relative.crossing_reverse
#check Relative.reverse_crossing
#check Relative.unit_crossing
#check Relative.free
#check Relative.counit_spec
#check Relative.adjunction
#check Relative.monad
#check Relative.hopf
#check Relative.delta_spec
#check Relative.eta_spec
#check Relative.equivalence
#check Relative.over
#check HopfDouble.Centralizer.adjunction
#check HopfDouble.Centralizer.hopf
#check HopfDouble.Centralizer.matrix
#check HopfDouble.Centralizer.centerEquivalence
#check HopfDouble.Centralizer.braided

-- Theorem 6.1. Both defining formulas for the distributive law.
#check transpose_operator
#check transfer_bijective
#check preserve
#check Relative.omega
#check Relative.omega_spec
#check omega_partial
#check omega_coefficient
#check Relative.exchange
#check Relative.exchange_unit
#check Relative.exchange_mul
#check Relative.unit_linear
#check Relative.mul_linear
#check Relative.law
#check Relative.invertible
#check Relative.law_tensor
#check Relative.law_one

-- Sections 6.2 and 6.3. Theorems 6.4, 6.5 and 6.9.
#check Relative.doubleAdjunction
#check Relative.double
#check Relative.double_obj
#check Relative.double_map
#check Relative.double_unit
#check Relative.double_mul
#check Relative.double_hopf
#check Relative.matrix
#check matrix_formula
#check Relative.centerEquivalence
#check Relative.braided
#check Relative.centerIsomorphism
#check Relative.strict_unit
#check Relative.strict_tensor
#check Relative.over_base
#check Relative.inverse_over
#check Relative.recover_action
#check Relative.recover_central
#check crossing_formula
#check Relative.lifted
#check Relative.upstairs_action
#check Relative.upstairs_mul
#check Relative.upstairs_delta
#check moduleCoend_universal
#check moduleCoend_obj
#check moduleCoend_action
#check moduleCoend_exists
#check fromCoends_hopf
#check fromCoends_matrix
#check fromCoends_isomorphism

-- Lemmas 5.2 and 5.4 for centralizable endofunctors.
#check CatLib.HopfDouble.Centralizer.map
#check CatLib.HopfDouble.Centralizer.natural
#check CatLib.HopfDouble.Centralizer.part_nat
#check CatLib.HopfDouble.Centralizer.map_unique
#check CatLib.HopfDouble.Centralizer.functor
#check CatLib.HopfDouble.Centralizer.comparison
#check CatLib.HopfDouble.Centralizer.comparison_spec
#check CatLib.HopfDouble.Centralizer.comparison_unique
#check CatLib.HopfDouble.Centralizer.tensor_ext
#check CatLib.HopfDouble.Centralizer.peel
#check CatLib.HopfDouble.Centralizer.peel_spec
#check CatLib.HopfDouble.Centralizer.attach
#check CatLib.HopfDouble.Centralizer.peel_attach
#check CatLib.HopfDouble.Centralizer.attach_peel
#check CatLib.HopfDouble.Centralizer.step
#check CatLib.HopfDouble.Centralizer.Word
#check CatLib.HopfDouble.Centralizer.empty
#check CatLib.HopfDouble.Centralizer.cons
#check CatLib.HopfDouble.Centralizer.power
#check CatLib.HopfDouble.Centralizer.words
#check CatLib.HopfDouble.Centralizer.Word.factor
#check CatLib.HopfDouble.Centralizer.factorization

-- Theorem 5.6(a), Lemmas 5.17–18 and Theorem 5.12 for opmonoidal endofunctors.
#check CatLib.HopfDouble.Centralizer.split
#check CatLib.HopfDouble.Centralizer.crossing
#check CatLib.HopfDouble.Centralizer.cross
#check CatLib.HopfDouble.Centralizer.freeFamily
#check CatLib.HopfDouble.Centralizer.triple
#check CatLib.HopfDouble.Centralizer.crossing_tensor
#check CatLib.HopfDouble.Centralizer.unit
#check CatLib.HopfDouble.Centralizer.unit_natural
#check CatLib.HopfDouble.Centralizer.crossing_unit
#check CatLib.HopfDouble.Centralizer.unit_crossing
#check CatLib.HopfDouble.Centralizer.map_crossing
#check CatLib.HopfDouble.Centralizer.mul
#check CatLib.HopfDouble.Centralizer.mul_spec
#check CatLib.HopfDouble.Centralizer.mul_natural
#check CatLib.HopfDouble.Centralizer.mul_unit
#check CatLib.HopfDouble.Centralizer.mul_map_unit
#check CatLib.HopfDouble.Centralizer.TensorLaw
#check CatLib.HopfDouble.Centralizer.action_tensor_iff
#check CatLib.HopfDouble.Centralizer.mul_assoc
#check CatLib.HopfDouble.Centralizer.oplaxMonad
#check CatLib.HopfDouble.Centralizer.UnitLaw
#check CatLib.HopfDouble.Centralizer.Object
#check CatLib.HopfDouble.Centralizer.Object.forget
#check CatLib.HopfDouble.Centralizer.action_unit_iff
#check CatLib.HopfDouble.Centralizer.comm_iff
#check CatLib.HopfDouble.Centralizer.toCenter
#check CatLib.HopfDouble.Centralizer.toCenter_bijective
#check CatLib.HopfDouble.Centralizer.centerIso
#check CatLib.HopfDouble.Centralizer.over
#check CatLib.HopfDouble.Centralizer.inverse_over

-- Theorem 5.6(b)–(c), Proposition 5.9 and tensor compatibility in Theorem 5.12.
#check CatLib.HopfDouble.Centralizer.stack
#check CatLib.HopfDouble.Centralizer.emptyPass
#check CatLib.HopfDouble.Centralizer.stack_natural
#check CatLib.HopfDouble.Centralizer.stack_post
#check CatLib.HopfDouble.Centralizer.stack_left
#check CatLib.HopfDouble.Centralizer.stack_right
#check CatLib.HopfDouble.Centralizer.stack_assoc
#check CatLib.HopfDouble.Centralizer.counit
#check CatLib.HopfDouble.Centralizer.delta
#check CatLib.HopfDouble.Centralizer.counit_spec
#check CatLib.HopfDouble.Centralizer.delta_spec
#check CatLib.HopfDouble.Centralizer.delta_natural
#check CatLib.HopfDouble.Centralizer.delta_post
#check CatLib.HopfDouble.Centralizer.delta_assoc
#check CatLib.HopfDouble.Centralizer.delta_left
#check CatLib.HopfDouble.Centralizer.delta_right
#check CatLib.HopfDouble.Centralizer.comonoidal
#check CatLib.HopfDouble.Centralizer.horizontal
#check CatLib.HopfDouble.Centralizer.vertical
#check CatLib.HopfDouble.Centralizer.interchange
#check CatLib.HopfDouble.Centralizer.horizontal_slide
#check CatLib.HopfDouble.Centralizer.vertical_close
#check CatLib.HopfDouble.Centralizer.Binary
#check CatLib.HopfDouble.Centralizer.stack_horizontal
#check CatLib.HopfDouble.Centralizer.lift_binary
#check CatLib.HopfDouble.Centralizer.stack_binary
#check CatLib.HopfDouble.Centralizer.binary_iff
#check CatLib.HopfDouble.Centralizer.close_stack
#check CatLib.HopfDouble.Centralizer.empty_binary
#check CatLib.HopfDouble.Centralizer.close_empty
#check CatLib.HopfDouble.Centralizer.unit_delta
#check CatLib.HopfDouble.Centralizer.unit_counit
#check CatLib.HopfDouble.Centralizer.part_binary
#check CatLib.HopfDouble.Centralizer.desc_binary
#check CatLib.HopfDouble.Centralizer.mul_delta
#check CatLib.HopfDouble.Centralizer.mul_counit
#check CatLib.HopfDouble.Centralizer.bimonad
#check CatLib.HopfDouble.Centralizer.Object.product
#check CatLib.HopfDouble.Centralizer.Object.one
#check CatLib.HopfDouble.Centralizer.Object.monoidal
#check CatLib.HopfDouble.Centralizer.Object.forgetMonoidal
#check CatLib.HopfDouble.Centralizer.comparisonMonoidal
#check CatLib.HopfDouble.Centralizer.strict_unit
#check CatLib.HopfDouble.Centralizer.strict_tensor

-- Proposition 5.9 and Theorem 5.6(d). The names R and L refer to the dual in Mathlib.
#check CatLib.HopfDouble.Centralizer.Along
#check CatLib.HopfDouble.Centralizer.Across
#check CatLib.HopfDouble.Centralizer.turn_right
#check CatLib.HopfDouble.Centralizer.turn_left
#check CatLib.HopfDouble.Centralizer.Along.isIso
#check CatLib.HopfDouble.Centralizer.left_right
#check CatLib.HopfDouble.Centralizer.right_left
#check CatLib.HopfDouble.Centralizer.tensorPairing_leftMate
#check CatLib.HopfDouble.Centralizer.turnR
#check CatLib.HopfDouble.Centralizer.turnL
#check CatLib.HopfDouble.Centralizer.turnR_post
#check CatLib.HopfDouble.Centralizer.turnR_pre
#check CatLib.HopfDouble.Centralizer.turnL_post
#check CatLib.HopfDouble.Centralizer.turnL_pre
#check CatLib.HopfDouble.Centralizer.turnR_input
#check CatLib.HopfDouble.Centralizer.turnL_input
#check CatLib.HopfDouble.Centralizer.restrict_tensor
#check CatLib.HopfDouble.Centralizer.restrict_unit
#check CatLib.HopfDouble.Centralizer.along
#check CatLib.HopfDouble.Centralizer.restrict_stack
#check CatLib.HopfDouble.Centralizer.pre_free
#check CatLib.HopfDouble.Centralizer.pass_comm
#check CatLib.HopfDouble.Centralizer.across_compatible
#check CatLib.HopfDouble.Centralizer.dualR
#check CatLib.HopfDouble.Centralizer.dualR_free
#check CatLib.HopfDouble.Centralizer.acrossR
#check CatLib.HopfDouble.Centralizer.dualL
#check CatLib.HopfDouble.Centralizer.dualL_free
#check CatLib.HopfDouble.Centralizer.acrossL
#check CatLib.HopfDouble.Centralizer.compatibleR
#check CatLib.HopfDouble.Centralizer.compatibleL
#check CatLib.HopfDouble.Centralizer.antipodeR
#check CatLib.HopfDouble.Centralizer.antipodeL
#check CatLib.HopfDouble.Centralizer.antipodeR_spec
#check CatLib.HopfDouble.Centralizer.antipodeL_spec

-- Proposition 5.9 without centralizability.
#check CatLib.HopfDouble.Centralizer.Across.right_unique
#check CatLib.HopfDouble.Centralizer.Across.left_unique
#check CatLib.HopfDouble.Centralizer.Across.tensor
#check CatLib.HopfDouble.Centralizer.unit_of_restrict
#check CatLib.HopfDouble.Centralizer.tensor_of_restrict
#check CatLib.HopfDouble.Centralizer.Matches.right
#check CatLib.HopfDouble.Centralizer.Matches.left
#check CatLib.HopfDouble.Centralizer.Matches.pairing
#check CatLib.HopfDouble.Centralizer.dualR_restrict
#check CatLib.HopfDouble.Centralizer.dualL_restrict
#check CatLib.HopfDouble.Centralizer.acrossR_all
#check CatLib.HopfDouble.Centralizer.acrossL_all
#check CatLib.HopfDouble.Centralizer.Object.rightDual
#check CatLib.HopfDouble.Centralizer.Object.pairingR
#check CatLib.HopfDouble.Centralizer.Object.rightRigid
#check CatLib.HopfDouble.Centralizer.Object.leftDual
#check CatLib.HopfDouble.Centralizer.Object.pairingL
#check CatLib.HopfDouble.Centralizer.Object.leftRigid
#check CatLib.HopfDouble.Centralizer.Object.rigid

-- Proposition 7.1, Corollary 7.3 and Theorem 7.4(a).
#check CatLib.HopfDouble.Pair.cross
#check CatLib.HopfDouble.Pair.equivalence
#check CatLib.HopfDouble.Pair.base
#check CatLib.HopfDouble.Pair.fromBase
#check CatLib.HopfDouble.Pair.base_free
#check CatLib.HopfDouble.Pair.push
#check CatLib.HopfDouble.Pair.transfer_family
#check CatLib.HopfDouble.Pair.preserve
#check CatLib.HopfDouble.Pair.structureMap
#check CatLib.HopfDouble.Pair.structureMap_spec
#check CatLib.HopfDouble.Pair.structureMap_unique
#check CatLib.HopfDouble.Pair.moduleObj
#check CatLib.HopfDouble.Pair.modulePart
#check CatLib.HopfDouble.Pair.moduleDesc
#check CatLib.HopfDouble.Pair.lift
#check CatLib.HopfDouble.Pair.lower_bijective
#check CatLib.HopfDouble.Pair.lower_family
#check CatLib.HopfDouble.Pair.forget
#check CatLib.HopfDouble.Pair.upper
#check CatLib.HopfDouble.Pair.lowerUniversal
#check CatLib.HopfDouble.Pair.centralizable_at
#check CatLib.HopfDouble.Pair.centralizable
#check CatLib.HopfDouble.Pair.upper_formula
#check CatLib.HopfDouble.Pair.unique_action
#check CatLib.HopfDouble.Pair.lifted
#check CatLib.HopfDouble.Pair.lifted_free
#check CatLib.HopfDouble.Pair.lifted_map

-- Theorem 7.4(b)–(c).
#check CatLib.HopfDouble.Pair.cross_eta
#check CatLib.HopfDouble.Pair.cross_delta
#check CatLib.HopfDouble.Pair.lifted_unit
#check CatLib.HopfDouble.Pair.lifted_free_tensor
#check CatLib.HopfDouble.Pair.lifted_crossing
#check CatLib.HopfDouble.Pair.lifted_mul
#check CatLib.HopfDouble.Pair.product_unit
#check CatLib.HopfDouble.Pair.product_mul
#check CatLib.HopfDouble.Pair.lifted_counit
#check CatLib.HopfDouble.Pair.stack_free
#check CatLib.HopfDouble.Pair.lifted_delta

-- Section 7.3, Proposition 7.5 and Theorem 7.6.
#check CatLib.MonadAlgebras.Lifting.Action.recover
#check CatLib.MonadAlgebras.Lifting.Action.unique
#check CatLib.StrictMonoidal.inverse
#check CatLib.HopfDouble.Centralizer.preserves
#check CatLib.HopfDouble.Centralizer.strict
#check CatLib.HopfDouble.Pair.actions
#check CatLib.HopfDouble.Pair.omega
#check CatLib.HopfDouble.Pair.omega_spec
#check CatLib.HopfDouble.Pair.cell_eq
#check CatLib.HopfDouble.Pair.exchange
#check CatLib.HopfDouble.Pair.recover
#check CatLib.HopfDouble.Pair.law
#check CatLib.HopfDouble.Pair.law_iso
#check CatLib.HopfDouble.Pair.double
#check CatLib.HopfDouble.Pair.double_unit
#check CatLib.HopfDouble.Pair.double_mul
#check CatLib.HopfDouble.Pair.cross_tensor
#check CatLib.HopfDouble.Pair.cross_one
#check CatLib.HopfDouble.Pair.bimonad
#check CatLib.HopfDouble.Pair.law_one
#check CatLib.HopfDouble.Pair.law_tensor
#check CatLib.HopfDouble.Pair.double_left
#check CatLib.HopfDouble.Pair.double_right
#check CatLib.HopfDouble.Pair.double_hopf
#check CatLib.HopfDouble.Pair.comparison
#check CatLib.HopfDouble.Pair.comparison_iso
#check CatLib.HopfDouble.Pair.iso
#check CatLib.HopfDouble.Pair.over
#check CatLib.HopfDouble.Pair.comparison_center
#check CatLib.HopfDouble.Pair.comparison_action
#check CatLib.HopfDouble.Pair.recover_action
#check CatLib.HopfDouble.Pair.recover_central
#check CatLib.HopfDouble.Pair.recover_crossing
#check CatLib.HopfDouble.Pair.comparison_strict
#check CatLib.HopfDouble.Pair.strict

-- Proposition 7.8 and Remark 7.9.
#check CatLib.HopfDouble.Pair.omega_partial
#check CatLib.HopfDouble.Pair.omega_coefficient
#check CatLib.HopfDouble.Pair.seed_fusion
#check CatLib.HopfDouble.Pair.inv_fusion
#check CatLib.HopfDouble.Pair.E
#check CatLib.HopfDouble.Pair.inverse_coefficient
#check CatLib.HopfDouble.Pair.coefficient_ext
#check CatLib.HopfDouble.Pair.mapped_coefficient_ext
#check CatLib.HopfDouble.Pair.omega_id

-- Theorem 8.4 and the coend coalgebra in §8.2.
#check CatLib.HopfDouble.Braided.centralizable_iff
#check CatLib.HopfDouble.Braided.left_part
#check CatLib.HopfDouble.Braided.left_map
#check CatLib.HopfDouble.Braided.right_part
#check CatLib.HopfDouble.Braided.right_map
#check CatLib.HopfDouble.Braided.aug
#check CatLib.HopfDouble.Braided.aug_u
#check CatLib.HopfDouble.Braided.aug_v
#check CatLib.HopfDouble.Braided.compatible
#check CatLib.HopfDouble.Braided.regular
#check CatLib.HopfDouble.Braided.algebra
#check CatLib.HopfDouble.Braided.standard
#check CatLib.HopfDouble.Braided.represented
#check CatLib.HopfDouble.Braided.left_formula
#check CatLib.HopfDouble.Braided.algebra_hopf
#check CatLib.HopfDouble.Braided.hopf
#check CatLib.HopfDouble.Braided.mirror_crossing
#check CatLib.HopfDouble.Braided.rightRepresentation
#check CatLib.HopfDouble.Braided.right_formula
#check CatLib.HopfDouble.Braided.right_standard
#check CatLib.HopfDouble.Braided.coendBialgebra
#check CatLib.HopfDouble.Braided.opposite_product
#check CatLib.HopfDouble.Braided.right_functor
#check CatLib.HopfDouble.Braided.right_unit
#check CatLib.HopfDouble.Braided.right_mul
#check CatLib.HopfDouble.Braided.right_delta
#check CatLib.HopfDouble.Braided.right_counit
#check CatLib.HopfDouble.Braided.same_coalgebra
#check CatLib.HopfDouble.Braided.coend_counit
#check CatLib.HopfDouble.Braided.coend_delta
#check CatLib.HopfDouble.Braided.coend_hopf

-- Sections 8.2 and 8.5.
#check CatLib.Bimonad.RightAlgebra.action_functor
#check CatLib.Bimonad.RightAlgebra.action_unit
#check CatLib.Bimonad.RightAlgebra.action_mul
#check CatLib.Bimonad.RightAlgebra.action_tensor
#check CatLib.Bimonad.RightAlgebra.action_mirror
#check CatLib.Bimonad.RightAlgebra.fusion
#check CatLib.Bimonad.Comparison.strict
#check CatLib.HopfDouble.Braided.coend_unit
#check CatLib.HopfDouble.Braided.coend_mul
#check CatLib.HopfDouble.Braided.tensorCoend
#check CatLib.HopfDouble.Braided.tensor_coaction
#check CatLib.HopfDouble.Braided.tensor_coefficient
#check CatLib.HopfDouble.Braided.tensorCentralizer
#check CatLib.HopfDouble.Braided.tensor_family
#check CatLib.HopfDouble.Braided.compareAction
#check CatLib.HopfDouble.Braided.modules
#check CatLib.HopfDouble.Braided.modules_iso
#check CatLib.HopfDouble.Braided.modules_strict
#check CatLib.HopfDouble.Braided.modules_over
#check CatLib.HopfDouble.Braided.modules_formula
#check CatLib.HopfDouble.Braided.centralizerObject
#check CatLib.HopfDouble.Braided.centralizer_coaction
#check CatLib.HopfDouble.Braided.tensor_hopf

-- Theorem 8.13, the right module comparison.
#check CatLib.Bimonad.RightAlgebra.action_central
#check CatLib.Bimonad.Augmented.Central.mirror
#check CatLib.Bimonad.Augmented.Central.sectionObj
#check CatLib.Bimonad.Augmented.Central.augmentation
#check CatLib.Bimonad.Augmented.Central.double_central
#check CatLib.Bimonad.Augmented.Central.double_regular
#check CatLib.Bimonad.Augmented.Central.hopf
#check CatLib.Bimonad.Augmented.Central.comparison
#check CatLib.Bimonad.Augmented.Central.iso
#check CatLib.Bimonad.Augmented.Central.over
#check CatLib.Bimonad.Augmented.Central.matrix
#check CatLib.Bimonad.Augmented.Central.braided
#check CatLib.HopfDouble.Braided.Double.rigidity
#check CatLib.HopfDouble.Braided.Double.objectIso
#check CatLib.HopfDouble.Braided.Double.algebra
#check CatLib.HopfDouble.Braided.Double.invertible
#check CatLib.HopfDouble.Braided.Double.modules_eq
#check CatLib.HopfDouble.Braided.Double.iso
#check CatLib.HopfDouble.Braided.Double.matrix
#check CatLib.HopfDouble.Braided.Double.braided
#check CatLib.HopfDouble.Braided.Double.over

-- Antipode switch, Remarks 8.9–8.10 and the remaining braided isomorphisms of Theorem 8.13.
#check CatLib.FusionCenter.map_isIso
#check CatLib.CenterOpposite.iso
#check CatLib.Bimonad.Switch.turn
#check CatLib.Bimonad.Switch.natural
#check CatLib.Bimonad.Switch.unit
#check CatLib.Bimonad.Switch.mul
#check CatLib.Bimonad.Switch.swap
#check CatLib.Bimonad.Switch.functor
#check CatLib.Bimonad.Switch.iso
#check CatLib.Bimonad.Switch.interchange
#check CatLib.Bimonad.Switch.shuffle
#check CatLib.Bimonad.Switch.tensor
#check CatLib.Bimonad.Switch.tensorIso
#check CatLib.Bimonad.Switch.oneIso
#check CatLib.Bimonad.Switch.monoidal
#check CatLib.Bimonad.Switch.centerIso
#check CatLib.Bimonad.Switch.center_braided
#check CatLib.Bimonad.Switch.rightCenterIso
#check CatLib.Bimonad.Switch.leftBraiding
#check CatLib.Bimonad.Switch.braided
#check CatLib.Bimonad.Switch.directIso
#check CatLib.Bimonad.Switch.direct_braided
#check CatLib.HopfDouble.Braided.Double.presentation
#check CatLib.HopfDouble.Braided.Double.rightBraiding
#check CatLib.HopfDouble.Braided.Double.leftBraiding
#check CatLib.HopfDouble.Braided.Double.leftIso
#check CatLib.HopfDouble.Braided.Double.left_braided
#check CatLib.HopfDouble.Braided.Double.mirrored
#check CatLib.HopfDouble.Braided.Double.mirrored_braided
#check CatLib.HopfDouble.Braided.Double.rightCenter
#check CatLib.HopfDouble.Braided.Double.rightCenter_braided

-- Sections 9.1–9.3 over a commutative ring.
#check CatLib.ScalarGenerators.reconstruction
#check CatLib.ScalarGenerators.ext
#check CatLib.ScalarGenerators.extend
#check CatLib.ScalarGenerators.extend_app
#check CatLib.HopfDouble.ScalarSum.universal
#check CatLib.HopfDouble.ScalarSum.coeff
#check CatLib.HopfDouble.ScalarSum.formula
#check CatLib.HopfDouble.ScalarSum.expansion
#check CatLib.HopfDouble.scalarCentralizer
#check CatLib.HopfDouble.Centralizer.additive
#check CatLib.HopfDouble.Centralizer.linear
#check CatLib.HopfDouble.ScalarSum.omega
#check CatLib.HopfDouble.ScalarSum.matrix
#check CatLib.HopfDouble.ScalarSum.induction
#check CatLib.HopfDouble.ScalarSum.linear_map
#check CatLib.HopfDouble.ScalarSum.additive
#check CatLib.HopfDouble.ScalarSum.linear
#check CatLib.HopfDouble.ScalarSum.rigid
#check CatLib.HopfDouble.ScalarSum.centerCoend
#check CatLib.HopfDouble.ScalarSum.coend_action
#check CatLib.HopfDouble.ScalarSum.coend_universal
#check CatLib.HopfDouble.ScalarSum.coend_object
#check CatLib.HopfDouble.ScalarSum.dualSum
#check CatLib.HopfDouble.ScalarSum.four
#check CatLib.HopfDouble.ScalarSum.decomposition
#check CatLib.HopfDouble.identity_fusion
#check CatLib.HopfDouble.Braided.ordinaryHopf
#check CatLib.HopfDouble.Braided.ordinary_invertible
#check CatLib.HopfDouble.Braided.ordinary_structure
#check CatLib.HopfDouble.Braided.based_unit
#check CatLib.HopfDouble.Braided.onCoend
#check CatLib.HopfDouble.Braided.onCoend_invertible
#check CatLib.HopfDouble.Universal.along
#check CatLib.HopfDouble.Universal.translate
#check CatLib.HopfDouble.Universal.translate_post
#check CatLib.HopfDouble.Universal.transport
#check CatLib.HopfDouble.Universal.transportIso
#check CatLib.HopfDouble.Universal.transport_app
#check CatLib.HopfDouble.ScalarSum.moduleHopf
#check CatLib.HopfDouble.ScalarSum.inCenter
#check CatLib.HopfDouble.ScalarSum.comparisonIso
#check CatLib.HopfDouble.ScalarSum.underlying
#check CatLib.HopfDouble.ScalarSum.inCenter_universal
#check CatLib.HopfDouble.ScalarSum.centerHopf
#check CatLib.HopfDouble.ScalarSum.center_invertible

-- Section 8.6 and the explicit coend R-matrix of the double in Section 8.8.
#check CatLib.HopfDouble.Braided.Coefficient.coaction
#check CatLib.HopfDouble.Braided.Coefficient.two_part
#check CatLib.HopfDouble.Braided.Coefficient.square
#check CatLib.HopfDouble.Braided.Coefficient.straight
#check CatLib.HopfDouble.Braided.Coefficient.encode
#check CatLib.HopfDouble.Braided.Coefficient.decode
#check CatLib.HopfDouble.Braided.Coefficient.formula
#check CatLib.HopfDouble.Braided.Coefficient.unique
#check CatLib.HopfDouble.Braided.Coefficient.matrix
#check CatLib.HopfDouble.Braided.Coefficient.right_crossing
#check CatLib.HopfDouble.Braided.Coefficient.reverse_input
#check CatLib.HopfDouble.Braided.Coefficient.left_crossing
#check CatLib.HopfDouble.Braided.Coefficient.counit
#check CatLib.HopfDouble.Braided.Coefficient.counit_spec
#check CatLib.HopfDouble.Braided.Coefficient.discard
#check CatLib.HopfDouble.Braided.Coefficient.reduce
#check CatLib.Bimonad.Comparison.pullBraiding
#check CatLib.Bimonad.Comparison.pull_braided
#check CatLib.Bimonad.Comparison.pull_crossing
#check CatLib.Bimonad.Comparison.pull_matrix
#check CatLib.Bimonad.transported_eq
#check CatLib.Bimonad.Augmented.Central.arrow
#check CatLib.Bimonad.Augmented.Central.comparison_eq
#check CatLib.Bimonad.Augmented.Central.first
#check CatLib.Bimonad.Augmented.Central.comparison_part
#check CatLib.Bimonad.Augmented.Central.matrix_transfer
#check CatLib.HopfDouble.Braided.Insert.place
#check CatLib.HopfDouble.Braided.Insert.tensor
#check CatLib.HopfDouble.Braided.Insert.comparison
#check CatLib.HopfDouble.Braided.Insert.unit_formula
#check CatLib.HopfDouble.Braided.Insert.free
#check CatLib.HopfDouble.Braided.Insert.first_spec
#check CatLib.HopfDouble.Braided.Insert.second_spec
#check CatLib.HopfDouble.Braided.Insert.matrix
#check CatLib.HopfDouble.Braided.Double.create
#check CatLib.HopfDouble.Braided.Double.coefficient
#check CatLib.HopfDouble.Braided.Double.coefficient_app
#check CatLib.HopfDouble.Braided.Double.encoded
#check CatLib.HopfDouble.Braided.Double.dualCounit
#check CatLib.HopfDouble.Braided.Double.coendUnit
#check CatLib.HopfDouble.Braided.Double.unit_formula
#check CatLib.HopfDouble.Braided.Double.first_formula
#check CatLib.HopfDouble.Braided.Double.second_formula
#check CatLib.HopfDouble.Braided.Double.diagram

-- The two products, Section 8.7 and the lifted action of Remark 8.11.
#check CatLib.HopfDouble.Relative.product_forward
#check CatLib.HopfDouble.Relative.product_reverse
#check CatLib.HopfDouble.Relative.transport_product
#check CatLib.HopfDouble.Braided.Insert.compare
#check CatLib.HopfDouble.Braided.Insert.forward_product
#check CatLib.HopfDouble.Braided.Insert.omega
#check CatLib.HopfDouble.Braided.Insert.component
#check CatLib.HopfDouble.Braided.Insert.invertible
#check CatLib.HopfDouble.Braided.Insert.inverse
#check CatLib.HopfDouble.Braided.Insert.lifted
#check CatLib.HopfDouble.Braided.Insert.unit_action
#check CatLib.HopfDouble.Braided.Insert.coend
