/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:40:57 +08:00
-/
module

import CatLib.FusionCategory.Signature.Cyclotomic
import CatLib.FusionCategory.Signature.WittCharge
import CatLib.Models.WZW.OddOrthogonal.Ising
import CatLib.Modular.WZW.OddOrthogonal.Skein
import CatLib.Models.WZW.OddOrthogonal.Double
import CatLib.Models.WZW.OddOrthogonal.CentralCharge
import CatLib.Models.WZW.OddOrthogonal.SuperRank
import CatLib.Models.WZW.OddOrthogonal.Square
import CatLib.Models.WZW.OddOrthogonal.Sequences
import CatLib.Models.WZW.OddOrthogonal.PrimeDetection
import CatLib.FusionCategory.Signature.Pointed.Kernel
import CatLib.FusionCategory.Signature.Pointed.Generators

/-! # Higher central charges and Witt groups

Ng, Rowell, Wang and Zhang, arXiv:2002.03570v3.
The squared central charge and the equivalence of fermion centralizers
prove the Ising relation directly.
-/

open CatLib

-- Section 2. The normalized fermionic S-matrix and cyclotomic square roots.
#print axioms Fermionic.Sector.signed_row
#print axioms Signature.signed_permutation
#print axioms Signature.nd_orbit
#print axioms Signature.slight_orbit
#print axioms Signature.root_integral
#print axioms Signature.root_totallyReal
#print axioms Signature.reduce_center
#print axioms Signature.commuting
#print axioms CommutingOrbit.cyclotomic
#print axioms Signature.cyclotomic

-- Section 3. Ordinary and relative Witt signatures.
#print axioms Signature.root
#print axioms Signature.Positive.action
#print axioms Signature.Positive.sign_mul
#print axioms Signature.Positive.sign_sq
#print axioms Signature.intrinsic_of_pu
#print axioms Signature.fp_class
#print axioms Signature.superFP_class
#print axioms Signature.superFP_baseChange
#print axioms Signature.prod
#print axioms Signature.center
#print axioms Signature.cat_class
#print axioms Signature.algebraicCat_class
#print axioms Signature.algebraicCat_eq_cat
#print axioms Signature.algebraicCat_gauss
#print axioms Signature.superCat_class
#print axioms Signature.superCat_baseChange
#print axioms Signature.cat_eq_fp

-- Section 4. Higher charges, the normalized transform and its kernel.
#print axioms FusionCenter.ribbon_galois_normalized_twists
#print axioms Signature.higherCentralCharge_natCast
#print axioms Signature.conjugate_gauss_norm
#print axioms Signature.normalized_gauss_torsion
#print axioms Signature.unique_vacuum
#print axioms Signature.vacuum_of_row
#print axioms Signature.integer_gauss_formula
#print axioms Signature.higher_integer_formula
#print axioms Signature.higher_algebraic_formula
#print axioms Signature.higher_formula
#print axioms Signature.higher_direct
#print axioms Signature.independent
#print axioms Signature.transform
#print axioms Signature.transform_not_injective
#print axioms Signature.transform_injOn
#print axioms Signature.unitary
#print axioms Signature.charge_eq
#print axioms Signature.normalized
#print axioms Signature.psi
#print axioms Signature.psi_eval
#print axioms Signature.psi_eq_iff
#print axioms Signature.mem_ker_psi

-- Section 5. The odd orthogonal vacuum product.
#print axioms WZW.quantumModel_global
#print axioms WZW.quantum_signature
#print axioms WZW.quantum_sign
#print axioms WZW.TypeB.Direction.equiv
#print axioms WZW.TypeB.Direction.value
#print axioms WZW.TypeB.vacuum_product
#print axioms WZW.TypeB.vacuum_eq

-- Sections 6 and 7. A family with isolated signatures even modulo pointed classes.
#print axioms WZW.TypeB.substitute
#print axioms WZW.TypeB.change_sine
#print axioms WZW.TypeB.long_pos
#print axioms WZW.TypeB.short_neg
#print axioms WZW.TypeB.vacuum_moved
#print axioms WZW.TypeB.vacuum_fixed
#print axioms WZW.TypeB.pairwise_cop
#print axioms WZW.TypeB.isolate
#print axioms WZW.TypeB.detect
#print axioms Signature.pointed_ker
#print axioms Signature.Separated.sums
#print axioms WZW.TypeB.separated
#print axioms WZW.TypeB.super_separated
#print axioms WZW.TypeB.distinct_super_sums
#print axioms Fermionic.baseChange_four
#print axioms Fermionic.baseChange_ising
#print axioms Fermionic.ising_order
#print axioms Fermionic.root_order

-- Consequences of the odd powers in (6.23).
#print axioms WZW.TypeB.IsingRelation
#print axioms WZW.TypeB.IsingRelation.order
#print axioms WZW.TypeB.IsingRelation.roots
#print axioms WZW.TypeB.IsingRelation.infinite_roots
#print axioms WZW.TypeB.IsingRelation.super_rank

-- Equation (6.23). Braided reconstruction from the orthogonal vector graph.
#print axioms BraidTower.full_local
#print axioms BraidTower.recognition_even
#print axioms WZW.OrthogonalDiagram.Lift.across
#print axioms WZW.OrthogonalDiagram.Lift.fits_of_pair
#print axioms WZW.OrthogonalDiagram.Graph.occurs
#print axioms WZW.OrthogonalDiagram.Graph.covers
#print axioms WZW.OrthogonalDiagram.Phases.excludes
#print axioms WZW.OrthogonalDiagram.Phases.connected
#print axioms WZW.OrthogonalDiagram.VectorData.spectrum
#print axioms WZW.OrthogonalDiagram.VectorData.skein
#print axioms WZW.OrthogonalDiagram.VectorData.spans
#print axioms WZW.OrthogonalDiagram.VectorData.recognition

-- The double of every type B model at level 2n + 1 lies in the Ising cycle.
#print axioms Fermionic.LinePair.extension
#print axioms WZW.OrthogonalDiagram.Reflection.equivalence
#print axioms WZW.OrthogonalDiagram.double_of_reverse
#print axioms WZW.OrthogonalDiagram.double
#print axioms WZW.TypeB.diagrams
#print axioms WZW.TypeB.diagram_edge
#print axioms WZW.TypeB.odd_loop
#print axioms WZW.TypeB.move_twist
#print axioms WZW.TypeB.neutral_line
#print axioms WZW.TypeB.line_spin
#print axioms WZW.TypeB.tensor_vector
#print axioms WZW.TypeB.in_ising_cycle

-- The Ising exponent and the order of the type B class.
#print axioms QuadraticPhase.odd_phase
#print axioms QuadraticPhase.even
#print axioms QuadraticPhase.translate_phase
#print axioms WZW.TypeB.level_phase
#print axioms WZW.TypeB.rho_phase
#print axioms WZW.TypeB.anomaly_phase
#print axioms WZW.quantum_gauss
#print axioms WZW.quantum_charge
#print axioms WZW.TypeB.witt_square
#print axioms WZW.TypeB.quantum_order
#print axioms WZW.TypeB.isingRelation
#print axioms WZW.TypeB.infinite_roots
#print axioms WZW.TypeB.super_rank

-- Theorem 7.3. Independent elements inside the s-simple order-two subgroup.
#print axioms SuperWitt.SSimple
#print axioms SuperWitt.simple_tensor
#print axioms SuperWitt.SSimple.orthogonal
#print axioms SuperWitt.piece_anisotropic
#print axioms SuperWitt.decomposition
#print axioms SuperWitt.piece_simple
#print axioms SuperWitt.orderTwo
#print axioms SuperWitt.reversal_sum
#print axioms SuperWitt.self_reverse_class
#print axioms SuperWitt.extension_anisotropic_of
#print axioms SuperWitt.Stable.radical
#print axioms SuperWitt.involution
#print axioms SuperWitt.orderTwo_exponent
#print axioms WZW.TypeB.separated_involutions
#print axioms WZW.TypeB.independent_involutions
#print axioms WZW.TypeB.infinite_rank

-- Equation (6.23) for the printed generator, including the short-root rank one case.
#print axioms SlTwo.SU2.standard_positive
#print axioms SlTwo.SU2.even_extension
#print axioms SlTwo.SU2.standard_gauss
#print axioms SlTwo.SU2.charge_two
#print axioms SlTwo.SU2.ising_generator
#print axioms SlTwo.SU2.Six.charge
#print axioms SlTwo.SU2.Six.Sector.connected
#print axioms SlTwo.SU2.Six.Sector.recognition
#print axioms SlTwo.SU2.Six.equivalent
#print axioms WZW.TypeB.rank_one_square
#print axioms WZW.TypeB.equation_623
#print axioms WZW.TypeB.order_32

-- Theorem 6.6 and Corollaries 6.7–6.8 for the full family of greedy sequences.
#print axioms WZW.TypeB.group_order
#print axioms WZW.TypeB.sine_root
#print axioms WZW.TypeB.Progression.root_fixed
#print axioms WZW.TypeB.Progression.long
#print axioms WZW.TypeB.Progression.short
#print axioms WZW.TypeB.Progression.moved
#print axioms WZW.TypeB.Progression.isolate
#print axioms WZW.TypeB.Progression.greedy
#print axioms WZW.TypeB.Progression.infinite_primes
#print axioms WZW.TypeB.Progression.family
#print axioms WZW.TypeB.Progression.independent
#print axioms WZW.TypeB.Progression.finite_kernel
#print axioms WZW.TypeB.Progression.in_unitary
#print axioms Signature.IsingFamily.subfamily
#print axioms Signature.IsingFamily.kernel
#print axioms Signature.IsingFamily.super_independent
#print axioms Signature.IsingFamily.faithful

-- Corollary 6.8, Remark 6.9 and Proposition 7.1.
#print axioms Signature.IsingFamily.match_square
#print axioms Signature.IsingFamily.formula
#print axioms Signature.IsingFamily.injective
#print axioms Signature.IsingFamily.range_eq
#print axioms Signature.IsingFamily.decomposition
#print axioms Signature.pointed_integral
#print axioms Signature.ising_not_integral
#print axioms Signature.ising_not_pointed
#print axioms Signature.square_pointed
#print axioms Signature.pointed_intersection
#print axioms WZW.TypeB.Progression.pointed_away
#print axioms WZW.TypeB.Progression.prime_test
#print axioms WZW.TypeB.Progression.prime_intersection
#print axioms WZW.TypeB.Progression.prime_range
#print axioms WZW.TypeB.Progression.prime_subgroup
#print axioms WZW.TypeB.Progression.decomposition

-- Remark 6.9 through Proposition 6.11, with a representative for each primary class.
#print axioms TorsionParity.square_one
#print axioms TorsionParity.sign
#print axioms Signature.Pointed.gauss
#print axioms Signature.Pointed.marked_gauss
#print axioms Signature.Pointed.odd_charge
#print axioms Signature.Pointed.product_pointed
#print axioms Signature.Pointed.Presents.add
#print axioms Signature.Pointed.Presents.neg
#print axioms Signature.Pointed.presents_zero
#print axioms Signature.Pointed.presents_iff
#print axioms Signature.Pointed.Presents.split
#print axioms Signature.Pointed.Presents.coprime
#print axioms Signature.Pointed.Presents.signature
#print axioms Signature.Pointed.phase_add
#print axioms Signature.Pointed.ker_iff
#print axioms Signature.Pointed.Presents.odd
#print axioms Signature.Pointed.Presents.primary
#print axioms Signature.Pointed.Atom.cancel
#print axioms Signature.Pointed.Atom.unique
#print axioms Signature.Pointed.Atom.order
#print axioms Signature.Pointed.Atom.trivial_signature
#print axioms Signature.Pointed.Atom.pair
#print axioms Signature.Pointed.paired_ker
#print axioms Signature.Pointed.paired_pointed
#print axioms Signature.Pointed.primary_alternative
#print axioms Signature.Pointed.paired_or_single
#print axioms Signature.Pointed.kernel
#print axioms Signature.Pointed.primary_injective

-- Realize all primary involutions by norm planes and identify the Ising power at 2.
#print axioms MetricNormPlane.norm_formula
#print axioms MetricNormPlane.polarization_add
#print axioms MetricNormPlane.anisotropic
#print axioms MetricNormPlane.gauss
#print axioms MetricNormPlane.sum_form
#print axioms MetricNormPlane.metric
#print axioms Signature.Pointed.twist
#print axioms Signature.Pointed.realize
#print axioms Signature.Pointed.plane
#print axioms Signature.Pointed.Presents.disjoint
#print axioms Signature.Pointed.primary_spec
#print axioms Signature.Pointed.atom
#print axioms Signature.Pointed.primary_inj
#print axioms Signature.Pointed.primary_characterization
#print axioms Signature.Pointed.primary_two
#print axioms Signature.Pointed.primary_kernel
#print axioms Signature.Pointed.infinite_kernel
