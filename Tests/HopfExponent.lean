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
import CatLib.HopfAlgebra.QuantumDouble.SimpleDimension
import CatLib.HopfAlgebra.Exponent.Cauchy
import CatLib.HopfAlgebra.Exponent.AntipodeSquare
import CatLib.HopfAlgebra.Exponent.Involutivity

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

-- Corollary 4.4 from a braided Hopf algebra and the exact involutivity criterion.
#print axioms YetterDrinfeld.Bosonization.relation_apply
#print axioms YetterDrinfeld.Bosonization.cross_mul
#print axioms YetterDrinfeld.Bosonization.p_j
#print axioms YetterDrinfeld.Bosonization.p_left
#print axioms YetterDrinfeld.Bosonization.p_right
#print axioms YetterDrinfeld.Bosonization.π_i
#print axioms YetterDrinfeld.Bosonization.π_j
#print axioms YetterDrinfeld.Bosonization.C_mul_J
#print axioms YetterDrinfeld.Bosonization.delta_mul
#print axioms YetterDrinfeld.Bosonization.delta_one
#print axioms YetterDrinfeld.Bosonization.delta_apply
#print axioms YetterDrinfeld.Bosonization.reassoc
#print axioms YetterDrinfeld.Bosonization.I_mul_J
#print axioms YetterDrinfeld.Bosonization.I_mul_C
#print axioms YetterDrinfeld.Bosonization.cross_delta
#print axioms YetterDrinfeld.Bosonization.coproduct_i
#print axioms YetterDrinfeld.Bosonization.coproduct_j
#print axioms YetterDrinfeld.Bosonization.Q_apply
#print axioms YetterDrinfeld.Bosonization.last_C
#print axioms YetterDrinfeld.Bosonization.coassoc_i
#print axioms YetterDrinfeld.Bosonization.coassoc_j
#print axioms YetterDrinfeld.Bosonization.left_i
#print axioms YetterDrinfeld.Bosonization.left_j
#print axioms YetterDrinfeld.Bosonization.right_i
#print axioms YetterDrinfeld.Bosonization.right_j
#print axioms YetterDrinfeld.Bosonization.bialgebra
#print axioms YetterDrinfeld.Bosonization.inclusion
#print axioms YetterDrinfeld.Bosonization.p_first_j
#print axioms YetterDrinfeld.Bosonization.p_first
#print axioms YetterDrinfeld.Bosonization.π_first_j
#print axioms YetterDrinfeld.Bosonization.π_comul_j
#print axioms YetterDrinfeld.Bosonization.π_comul_i
#print axioms YetterDrinfeld.Bosonization.projection
#print axioms YetterDrinfeld.Bosonization.comul_p
#print axioms YetterDrinfeld.Bosonization.counit_p
#print axioms YetterDrinfeld.Bosonization.forget
#print axioms YetterDrinfeld.Bosonization.tensor_prod
#print axioms YetterDrinfeld.Bosonization.normal
#print axioms YetterDrinfeld.Bosonization.factor
#print axioms YetterDrinfeld.Bosonization.hopf
#print axioms YetterDrinfeld.Bosonization.cancel_base
#print axioms YetterDrinfeld.Bosonization.antipode_j
#print axioms YetterDrinfeld.Bosonization.right_integral
#print axioms YetterDrinfeld.Bosonization.maschke_right
#print axioms YetterDrinfeld.Bosonization.semisimple
#print axioms YetterDrinfeld.Bosonization.fromV_mul
#print axioms YetterDrinfeld.Bosonization.fromH_mul
#print axioms YetterDrinfeld.Bosonization.dual_integral
#print axioms YetterDrinfeld.Bosonization.cosemisimple
#print axioms YetterDrinfeld.Bosonization.coordinates
#print axioms YetterDrinfeld.Bosonization.braided_cubic
#print axioms YetterDrinfeld.Bosonization.braided_order
#print axioms YetterDrinfeld.Bosonization.braided_cubic_charZero
#print axioms YetterDrinfeld.Bosonization.braided_triangular
#print axioms YetterDrinfeld.TrivialHopf.braided
#print axioms HopfExponent.cosemisimple_base
#print axioms HopfExponent.braidedCubic_iff
#print axioms HopfExponent.braidedCubic_charZero

-- The transpose convention for factorizability and the stronger dimension bound.
example {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] (q : QuasitriangularStructure k H)
    (h : q.IsFactorizable) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [IsSimpleModule H V] :
    Module.finrank k V ^ 2 ∣ Module.finrank k H :=
  q.sq_simple_finrank_dvd V h

example (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [CharZero k] [IsSemisimpleRing H] :
    HopfExponent.sweedlerExponent k H ∣ Module.finrank k H ^ 3 :=
  (HopfExponent.period_iff_sweedler k H _).mp (HopfExponent.cubic_charZero k H)

#print axioms QuasitriangularStructure.ofUniversalRMatrix_universalRMatrix
#print axioms QuasitriangularStructure.isFactorizable_iff
#print axioms QuasitriangularStructure.simple_finrank_dvd
#print axioms QuasitriangularStructure.sq_simple_finrank_dvd
#print axioms QuantumDouble.factorizable
#print axioms QuantumDouble.simple_finrank_dvd
#print axioms QuantumDouble.simple_presented_finrank_dvd
#print axioms HopfExponent.exponent_eq_sweedler
#print axioms HopfExponent.sweedler_cauchy
#print axioms HopfExponent.sweedler_triangular
#print axioms HopfExponent.power_cube
