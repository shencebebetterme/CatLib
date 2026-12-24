/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:32:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Canonical
public import CatLib.HopfAlgebra.Exponent.Dimension
public import CatLib.HopfAlgebra.Exponent.FiniteOrder
public import CatLib.HopfAlgebra.Exponent.Triangular
public import CatLib.HopfAlgebra.Exponent.SkewPrimitive
public import CatLib.HopfAlgebra.QuantumDouble.Twist
public import CatLib.HopfAlgebra.Exponent.Cauchy
public import CatLib.HopfAlgebra.Exponent.AntipodeSquare
public import CatLib.HopfAlgebra.Exponent.Involutivity

/-! # On the exponent of finite-dimensional Hopf algebras

Pavel Etingof and Shlomo Gelaki, [arXiv:math/9812151v2](https://arxiv.org/abs/math/9812151v2).
-/

open CatLib

-- Definition 2.1 and Proposition 2.2, in finite dimension.
#check HopfExponent.shift
#check HopfExponent.power
#check HopfExponent.power_succ
#check HopfExponent.power_involutive
#check HopfExponent.exponent
#check HopfExponent.groupLike_power
#check HopfExponent.groupLike_dvd
#check HopfExponent.group_algebra
#check HopfExponent.dvd_iff
#check HopfExponent.map_power
#check HopfExponent.subalgebra
#check HopfExponent.quotient
#check HopfExponent.congr
#check HopfExponent.power_extend
#check HopfExponent.baseChange

-- Theorem 2.5. All four tests, including arbitrary nonzero solutions.
#check HopfExponent.tensorPower
#check HopfExponent.code
#check HopfExponent.code_power
#check HopfExponent.rProduct
#check HopfExponent.embed_power
#check HopfExponent.rProduct_iff
#check HopfExponent.drinfeld_iff
#check HopfExponent.monodromy_power
#check HopfExponent.double_groupLike_power
#check HopfExponent.grouplike_drinfeld
#check HopfExponent.monodromy_iff
#check HopfExponent.solution_factors
#check HopfExponent.solution_iff

-- Theorem 3.3 via invariance of the braiding on the center.
#check HopfExponent.action_crossing
#check HopfExponent.center_test
#check HopfExponent.center_period
#check HopfExponent.tensor_invariant
#check HopfExponent.exponent_invariant
#check HopfExponent.twist_test
#check HopfExponent.twist

-- Theorem 4.2.
#check HopfExponent.triangular_split
#check HopfExponent.triangular

-- Theorem 4.3, including descent from characteristic zero.
#check HopfExponent.pivot_spherical
#check HopfExponent.blocks
#check HopfExponent.simple_dvd
#check HopfExponent.double_involutive
#check HopfExponent.drinfeld_central
#check HopfExponent.block_power
#check HopfExponent.cubic_split
#check HopfExponent.period_extend
#check HopfExponent.period_descend
#check HopfExponent.period_transport
#check HopfExponent.cubic_charZero
#check HopfExponent.cubic_lift
#check HopfExponent.cubic_geometric
#check HopfExponent.cubic
#check HopfExponent.finite

-- Lemma 4.7.
#check HopfExponent.Det.pair
#check HopfExponent.Det.shearEquiv
#check HopfExponent.Det.det_diagonal
#check HopfExponent.Det.canonical_det
#check HopfExponent.Det.drinfeld_det

-- Theorem 4.8 and Corollaries 4.9–4.10.
#check HopfExponent.central_power
#check HopfExponent.central_det
#check HopfExponent.central_unique
#check HopfExponent.central_order
#check HopfExponent.drinfeld_order
#check HopfExponent.eigenvalue_power
#check HopfExponent.bound
#check HopfExponent.bound_pos
#check HopfExponent.unipotent_split
#check HopfExponent.decode_power
#check HopfExponent.difference_extend
#check HopfExponent.unipotent
#check HopfExponent.finite_of_semisimple
#check HopfExponent.positive_bound
#check HopfExponent.finite_positive

-- Proposition 2.2(4–6), Example 2.4, Corollaries 2.6 and 3.4.
#check HopfExponent.dual
#check HopfExponent.tensor
#check HopfExponent.two_iff_shift
#check HopfExponent.two_iff
#check HopfExponent.two
#check HopfExponent.opposite
#check HopfExponent.coopposite
#check HopfExponent.shift_skew
#check HopfExponent.shift_skew_pow
#check HopfExponent.skew_power
#check HopfExponent.select_mul
#check HopfExponent.select_term
#check HopfExponent.select_power
#check HopfExponent.select_blocks
#check HopfExponent.skew_period
#check HopfExponent.skew_dvd
#check HopfExponent.nontrivial_skew
#check HopfExponent.skew_infinite
#check HopfExponent.pointed_infinite
#check HopfExponent.outside_cyclic
#check QuasiExponent.exponent_double

-- Proposition 3.2, including the twisted quasitriangular structure.
#check IsBialgebraTwist.map
#check QuantumDouble.Twist.pair_ext
#check QuantumDouble.Twist.pair_comul
#check QuantumDouble.Twist.pair_lift
#check QuantumDouble.Twist.push_action
#check QuantumDouble.Twist.comul
#check QuantumDouble.Twist.counit
#check QuantumDouble.Twist.hopfEquiv
#check QuantumDouble.Twist.crossing
#check QuantumDouble.Twist.swap_action
#check QuantumDouble.Twist.cross_action
#check QuantumDouble.Twist.map_R
#check QuantumDouble.Twist.quasitriangular_equiv

-- Questions 5.1 and 5.2, including all positive characteristics.
#check HopfExponent.reflect_torsion
#check HopfExponent.ordinary_transfer
#check HopfExponent.transfer_period
#check HopfExponent.period_reflect
#check HopfExponent.lift_semisimple
#check HopfExponent.exponent_lift
#check HopfExponent.cauchy_geometric
#check HopfExponent.prime_dvd_iff
#check HopfExponent.prime_power_iff

-- Corollary 4.4 on coinvariants.
#check HopfExponent.Coaction.evaluate_one
#check HopfExponent.Coaction.evaluate_mul
#check HopfExponent.Coaction.power
#check HopfExponent.Coaction.period
#check HopfExponent.Coaction.order
#check HopfExponent.Coaction.project_antipode
#check HopfExponent.Coaction.square
#check HopfExponent.Coaction.cubic_bound
#check HopfExponent.Coaction.triangular_bound
#check HopfExponent.Coaction.coinvariant_coordinates
#check HopfExponent.Coaction.coinvariant_cubic
#check HopfExponent.Coaction.coinvariant_triangular

-- Corollary 4.4 from a braided Hopf algebra and the exact involutivity criterion.
#check YetterDrinfeld.Bosonization.relation_apply
#check YetterDrinfeld.Bosonization.cross_mul
#check YetterDrinfeld.Bosonization.p_j
#check YetterDrinfeld.Bosonization.p_left
#check YetterDrinfeld.Bosonization.p_right
#check YetterDrinfeld.Bosonization.π_i
#check YetterDrinfeld.Bosonization.π_j
#check YetterDrinfeld.Bosonization.C_mul_J
#check YetterDrinfeld.Bosonization.delta_mul
#check YetterDrinfeld.Bosonization.delta_one
#check YetterDrinfeld.Bosonization.delta_apply
#check YetterDrinfeld.Bosonization.reassoc
#check YetterDrinfeld.Bosonization.I_mul_J
#check YetterDrinfeld.Bosonization.I_mul_C
#check YetterDrinfeld.Bosonization.cross_delta
#check YetterDrinfeld.Bosonization.coproduct_i
#check YetterDrinfeld.Bosonization.coproduct_j
#check YetterDrinfeld.Bosonization.Q_apply
#check YetterDrinfeld.Bosonization.last_C
#check YetterDrinfeld.Bosonization.coassoc_i
#check YetterDrinfeld.Bosonization.coassoc_j
#check YetterDrinfeld.Bosonization.left_i
#check YetterDrinfeld.Bosonization.left_j
#check YetterDrinfeld.Bosonization.right_i
#check YetterDrinfeld.Bosonization.right_j
#check YetterDrinfeld.Bosonization.bialgebra
#check YetterDrinfeld.Bosonization.inclusion
#check YetterDrinfeld.Bosonization.p_first_j
#check YetterDrinfeld.Bosonization.p_first
#check YetterDrinfeld.Bosonization.π_first_j
#check YetterDrinfeld.Bosonization.π_comul_j
#check YetterDrinfeld.Bosonization.π_comul_i
#check YetterDrinfeld.Bosonization.projection
#check YetterDrinfeld.Bosonization.comul_p
#check YetterDrinfeld.Bosonization.counit_p
#check YetterDrinfeld.Bosonization.forget
#check YetterDrinfeld.Bosonization.tensor_prod
#check YetterDrinfeld.Bosonization.normal
#check YetterDrinfeld.Bosonization.factor
#check YetterDrinfeld.Bosonization.hopf
#check YetterDrinfeld.Bosonization.cancel_base
#check YetterDrinfeld.Bosonization.antipode_j
#check YetterDrinfeld.Bosonization.right_integral
#check YetterDrinfeld.Bosonization.maschke_right
#check YetterDrinfeld.Bosonization.semisimple
#check YetterDrinfeld.Bosonization.fromV_mul
#check YetterDrinfeld.Bosonization.fromH_mul
#check YetterDrinfeld.Bosonization.dual_integral
#check YetterDrinfeld.Bosonization.cosemisimple
#check YetterDrinfeld.Bosonization.coordinates
#check YetterDrinfeld.Bosonization.braided_cubic
#check YetterDrinfeld.Bosonization.braided_order
#check YetterDrinfeld.Bosonization.braided_cubic_charZero
#check YetterDrinfeld.Bosonization.braided_triangular
#check YetterDrinfeld.TrivialHopf.braided
#check HopfExponent.cosemisimple_base
#check HopfExponent.braidedCubic_iff
#check HopfExponent.braidedCubic_charZero
