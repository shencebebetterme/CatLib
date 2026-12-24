/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:32:19 +08:00
-/
module

import CatLib.HopfAlgebra.Exponent.Canonical
import CatLib.HopfAlgebra.Exponent.Dimension
import CatLib.HopfAlgebra.Exponent.FiniteOrder
import CatLib.HopfAlgebra.Exponent.Triangular
import CatLib.HopfAlgebra.Exponent.SkewPrimitive
import CatLib.HopfAlgebra.QuantumDouble.Twist
import CatLib.HopfAlgebra.Exponent.Cauchy
import CatLib.HopfAlgebra.Exponent.AntipodeSquare

/-! # On the exponent of finite-dimensional Hopf algebras

Pavel Etingof and Shlomo Gelaki, [arXiv:math/9812151v2](https://arxiv.org/abs/math/9812151v2).
-/

open CatLib

-- Definition 2.1 and Proposition 2.2, in finite dimension.
#print axioms HopfExponent.shift
#print axioms HopfExponent.power
#print axioms HopfExponent.power_succ
#print axioms HopfExponent.power_involutive
#print axioms HopfExponent.exponent
#print axioms HopfExponent.groupLike_power
#print axioms HopfExponent.groupLike_dvd
#print axioms HopfExponent.group_algebra
#print axioms HopfExponent.dvd_iff
#print axioms HopfExponent.map_power
#print axioms HopfExponent.subalgebra
#print axioms HopfExponent.quotient
#print axioms HopfExponent.congr
#print axioms HopfExponent.power_extend
#print axioms HopfExponent.baseChange

-- Theorem 2.5. All four tests, including arbitrary nonzero solutions.
#print axioms HopfExponent.tensorPower
#print axioms HopfExponent.code
#print axioms HopfExponent.code_power
#print axioms HopfExponent.rProduct
#print axioms HopfExponent.embed_power
#print axioms HopfExponent.rProduct_iff
#print axioms HopfExponent.drinfeld_iff
#print axioms HopfExponent.monodromy_power
#print axioms HopfExponent.double_groupLike_power
#print axioms HopfExponent.grouplike_drinfeld
#print axioms HopfExponent.monodromy_iff
#print axioms HopfExponent.solution_factors
#print axioms HopfExponent.solution_iff

-- Theorem 3.3 via invariance of the braiding on the center.
#print axioms HopfExponent.action_crossing
#print axioms HopfExponent.center_test
#print axioms HopfExponent.center_period
#print axioms HopfExponent.tensor_invariant
#print axioms HopfExponent.exponent_invariant
#print axioms HopfExponent.twist_test
#print axioms HopfExponent.twist

-- Theorem 4.2.
#print axioms HopfExponent.triangular_split
#print axioms HopfExponent.triangular

-- Theorem 4.3, including descent from characteristic zero.
#print axioms HopfExponent.pivot_spherical
#print axioms HopfExponent.blocks
#print axioms HopfExponent.simple_dvd
#print axioms HopfExponent.double_involutive
#print axioms HopfExponent.drinfeld_central
#print axioms HopfExponent.block_power
#print axioms HopfExponent.cubic_split
#print axioms HopfExponent.period_extend
#print axioms HopfExponent.period_descend
#print axioms HopfExponent.period_transport
#print axioms HopfExponent.cubic_charZero
#print axioms HopfExponent.cubic_lift
#print axioms HopfExponent.cubic_geometric
#print axioms HopfExponent.cubic
#print axioms HopfExponent.finite

-- Lemma 4.7.
#print axioms HopfExponent.Det.pair
#print axioms HopfExponent.Det.shearEquiv
#print axioms HopfExponent.Det.det_diagonal
#print axioms HopfExponent.Det.canonical_det
#print axioms HopfExponent.Det.drinfeld_det

-- Theorem 4.8 and Corollaries 4.9–4.10.
#print axioms HopfExponent.central_power
#print axioms HopfExponent.central_det
#print axioms HopfExponent.central_unique
#print axioms HopfExponent.central_order
#print axioms HopfExponent.drinfeld_order
#print axioms HopfExponent.eigenvalue_power
#print axioms HopfExponent.bound
#print axioms HopfExponent.bound_pos
#print axioms HopfExponent.unipotent_split
#print axioms HopfExponent.decode_power
#print axioms HopfExponent.difference_extend
#print axioms HopfExponent.unipotent
#print axioms HopfExponent.finite_of_semisimple
#print axioms HopfExponent.positive_bound
#print axioms HopfExponent.finite_positive

-- Proposition 2.2(4–6), Example 2.4, Corollaries 2.6 and 3.4.
#print axioms HopfExponent.dual
#print axioms HopfExponent.tensor
#print axioms HopfExponent.two_iff_shift
#print axioms HopfExponent.two_iff
#print axioms HopfExponent.two
#print axioms HopfExponent.opposite
#print axioms HopfExponent.coopposite
#print axioms HopfExponent.shift_skew
#print axioms HopfExponent.shift_skew_pow
#print axioms HopfExponent.skew_power
#print axioms HopfExponent.select_mul
#print axioms HopfExponent.select_term
#print axioms HopfExponent.select_power
#print axioms HopfExponent.select_blocks
#print axioms HopfExponent.skew_period
#print axioms HopfExponent.skew_dvd
#print axioms HopfExponent.nontrivial_skew
#print axioms HopfExponent.skew_infinite
#print axioms HopfExponent.pointed_infinite
#print axioms HopfExponent.outside_cyclic
#print axioms QuasiExponent.exponent_double

-- Proposition 3.2, including the twisted quasitriangular structure.
#print axioms IsBialgebraTwist.map
#print axioms QuantumDouble.Twist.pair_ext
#print axioms QuantumDouble.Twist.pair_comul
#print axioms QuantumDouble.Twist.pair_lift
#print axioms QuantumDouble.Twist.push_action
#print axioms QuantumDouble.Twist.comul
#print axioms QuantumDouble.Twist.counit
#print axioms QuantumDouble.Twist.hopfEquiv
#print axioms QuantumDouble.Twist.crossing
#print axioms QuantumDouble.Twist.swap_action
#print axioms QuantumDouble.Twist.cross_action
#print axioms QuantumDouble.Twist.map_R
#print axioms QuantumDouble.Twist.quasitriangular_equiv

-- Questions 5.1 and 5.2, including all positive characteristics.
#print axioms HopfExponent.reflect_torsion
#print axioms HopfExponent.ordinary_transfer
#print axioms HopfExponent.transfer_period
#print axioms HopfExponent.period_reflect
#print axioms HopfExponent.lift_semisimple
#print axioms HopfExponent.exponent_lift
#print axioms HopfExponent.cauchy_geometric
#print axioms HopfExponent.prime_dvd_iff
#print axioms HopfExponent.prime_power_iff

-- Corollary 4.4 on coinvariants.
#print axioms HopfExponent.Coaction.evaluate_one
#print axioms HopfExponent.Coaction.evaluate_mul
#print axioms HopfExponent.Coaction.power
#print axioms HopfExponent.Coaction.period
#print axioms HopfExponent.Coaction.order
#print axioms HopfExponent.Coaction.project_antipode
#print axioms HopfExponent.Coaction.square
#print axioms HopfExponent.Coaction.cubic_bound
#print axioms HopfExponent.Coaction.triangular_bound
#print axioms HopfExponent.Coaction.coinvariant_coordinates
#print axioms HopfExponent.Coaction.coinvariant_cubic
#print axioms HopfExponent.Coaction.coinvariant_triangular
