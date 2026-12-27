/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:40:57 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Cyclotomic
public import CatLib.FusionCategory.Signature.WittCharge
public import CatLib.Models.WZW.OddOrthogonal.Ising
public import CatLib.Modular.WZW.OddOrthogonal.Skein
public import CatLib.Models.WZW.OddOrthogonal.Double
public import CatLib.Models.WZW.OddOrthogonal.CentralCharge
public import CatLib.Models.WZW.OddOrthogonal.SuperRank
public import CatLib.Models.WZW.OddOrthogonal.Square
public import CatLib.Models.WZW.OddOrthogonal.Sequences
public import CatLib.Models.WZW.OddOrthogonal.PrimeDetection
public import CatLib.FusionCategory.Signature.Pointed.Kernel
public import CatLib.FusionCategory.Signature.Pointed.Generators

/-! # Higher central charges and Witt groups

Ng, Rowell, Wang and Zhang, arXiv:2002.03570v3.
The squared central charge and the equivalence of fermion centralizers
prove the Ising relation directly.
-/

open CatLib

-- Section 2. The normalized fermionic S-matrix and cyclotomic square roots.
#check Fermionic.Sector.signed_row
#check Signature.signed_permutation
#check Signature.nd_orbit
#check Signature.slight_orbit
#check Signature.root_integral
#check Signature.root_totallyReal
#check Signature.reduce_center
#check Signature.commuting
#check CommutingOrbit.cyclotomic
#check Signature.cyclotomic

-- Section 3. Ordinary and relative Witt signatures.
#check Signature.root
#check Signature.Positive.action
#check Signature.Positive.sign_mul
#check Signature.Positive.sign_sq
#check Signature.intrinsic_of_pu
#check Signature.fp_class
#check Signature.superFP_class
#check Signature.superFP_baseChange
#check Signature.prod
#check Signature.center
#check Signature.cat_class
#check Signature.algebraicCat_class
#check Signature.algebraicCat_eq_cat
#check Signature.algebraicCat_gauss
#check Signature.superCat_class
#check Signature.cat_eq_fp

-- Section 4. Higher charges, the normalized transform and its kernel.
#check FusionCenter.ribbon_galois_normalized_twists
#check Signature.higherCentralCharge_natCast
#check Signature.conjugate_gauss_norm
#check Signature.normalized_gauss_torsion
#check Signature.unique_vacuum
#check Signature.vacuum_of_row
#check Signature.integer_gauss_formula
#check Signature.higher_integer_formula
#check Signature.higher_algebraic_formula
#check Signature.higher_formula
#check Signature.higher_direct
#check Signature.independent
#check Signature.transform
#check Signature.transform_not_injective
#check Signature.transform_injOn
#check Signature.unitary
#check Signature.charge_eq
#check Signature.normalized
#check Signature.psi
#check Signature.psi_eval
#check Signature.psi_eq_iff
#check Signature.mem_ker_psi

-- Section 5. The odd orthogonal vacuum product.
#check WZW.quantumModel_global
#check WZW.quantum_signature
#check WZW.quantum_sign
#check WZW.TypeB.Direction.equiv
#check WZW.TypeB.Direction.value
#check WZW.TypeB.vacuum_product
#check WZW.TypeB.vacuum_eq

-- Sections 6 and 7. A family with isolated signatures even modulo pointed classes.
#check WZW.TypeB.substitute
#check WZW.TypeB.change_sine
#check WZW.TypeB.long_pos
#check WZW.TypeB.short_neg
#check WZW.TypeB.vacuum_moved
#check WZW.TypeB.vacuum_fixed
#check WZW.TypeB.pairwise_cop
#check WZW.TypeB.isolate
#check WZW.TypeB.detect
#check Signature.pointed_ker
#check Signature.Separated.sums
#check WZW.TypeB.separated
#check WZW.TypeB.super_separated
#check WZW.TypeB.distinct_super_sums
#check Fermionic.baseChange_four
#check Fermionic.baseChange_ising
#check Fermionic.ising_order
#check Fermionic.root_order

-- Consequences of the odd powers in (6.23).
#check WZW.TypeB.IsingRelation
#check WZW.TypeB.IsingRelation.order
#check WZW.TypeB.IsingRelation.roots
#check WZW.TypeB.IsingRelation.infinite_roots
#check WZW.TypeB.IsingRelation.super_rank

-- Equation (6.23). Braided reconstruction from the orthogonal vector graph.
#check BraidTower.full_local
#check BraidTower.recognition_even
#check WZW.OrthogonalDiagram.Lift.across
#check WZW.OrthogonalDiagram.Lift.fits_of_pair
#check WZW.OrthogonalDiagram.Graph.occurs
#check WZW.OrthogonalDiagram.Graph.covers
#check WZW.OrthogonalDiagram.Phases.excludes
#check WZW.OrthogonalDiagram.Phases.connected
#check WZW.OrthogonalDiagram.VectorData.spectrum
#check WZW.OrthogonalDiagram.VectorData.skein
#check WZW.OrthogonalDiagram.VectorData.spans
#check WZW.OrthogonalDiagram.VectorData.recognition

-- The double of every type B model at level 2n + 1 lies in the Ising cycle.
#check Fermionic.LinePair.extension
#check WZW.OrthogonalDiagram.Reflection.equivalence
#check WZW.OrthogonalDiagram.double_of_reverse
#check WZW.OrthogonalDiagram.double
#check WZW.TypeB.diagrams
#check WZW.TypeB.diagram_edge
#check WZW.TypeB.odd_loop
#check WZW.TypeB.move_twist
#check WZW.TypeB.neutral_line
#check WZW.TypeB.line_spin
#check WZW.TypeB.tensor_vector
#check WZW.TypeB.in_ising_cycle

-- The Ising exponent and the order of the type B class.
#check QuadraticPhase.odd_phase
#check QuadraticPhase.even
#check QuadraticPhase.translate_phase
#check WZW.TypeB.level_phase
#check WZW.TypeB.rho_phase
#check WZW.TypeB.anomaly_phase
#check WZW.quantum_gauss
#check WZW.quantum_charge
#check WZW.TypeB.witt_square
#check WZW.TypeB.quantum_order
#check WZW.TypeB.isingRelation
#check WZW.TypeB.infinite_roots
#check WZW.TypeB.super_rank

-- Theorem 7.3. Independent elements inside the s-simple order-two subgroup.
#check SuperWitt.SSimple
#check SuperWitt.simple_tensor
#check SuperWitt.SSimple.orthogonal
#check SuperWitt.piece_anisotropic
#check SuperWitt.decomposition
#check SuperWitt.piece_simple
#check SuperWitt.orderTwo
#check SuperWitt.reversal_sum
#check SuperWitt.self_reverse_class
#check SuperWitt.extension_anisotropic_of
#check SuperWitt.Stable.radical
#check SuperWitt.involution
#check SuperWitt.orderTwo_exponent
#check WZW.TypeB.separated_involutions
#check WZW.TypeB.independent_involutions
#check WZW.TypeB.infinite_rank

-- Equation (6.23) for the printed generator, including the short-root rank one case.
#check SlTwo.SU2.standard_positive
#check SlTwo.SU2.even_extension
#check SlTwo.SU2.standard_gauss
#check SlTwo.SU2.charge_two
#check SlTwo.SU2.ising_generator
#check SlTwo.SU2.Six.charge
#check SlTwo.SU2.Six.Sector.connected
#check SlTwo.SU2.Six.Sector.recognition
#check SlTwo.SU2.Six.equivalent
#check WZW.TypeB.rank_one_square
#check WZW.TypeB.equation_623
#check WZW.TypeB.order_32

-- Theorem 6.6 and Corollaries 6.7–6.8 for the full family of greedy sequences.
#check WZW.TypeB.group_order
#check WZW.TypeB.sine_root
#check WZW.TypeB.Progression.root_fixed
#check WZW.TypeB.Progression.long
#check WZW.TypeB.Progression.short
#check WZW.TypeB.Progression.moved
#check WZW.TypeB.Progression.isolate
#check WZW.TypeB.Progression.greedy
#check WZW.TypeB.Progression.infinite_primes
#check WZW.TypeB.Progression.family
#check WZW.TypeB.Progression.independent
#check WZW.TypeB.Progression.finite_kernel
#check WZW.TypeB.Progression.in_unitary
#check Signature.IsingFamily.subfamily
#check Signature.IsingFamily.kernel
#check Signature.IsingFamily.super_independent
#check Signature.IsingFamily.faithful

-- Corollary 6.8, Remark 6.9 and Proposition 7.1.
#check Signature.IsingFamily.match_square
#check Signature.IsingFamily.formula
#check Signature.IsingFamily.injective
#check Signature.IsingFamily.range_eq
#check Signature.IsingFamily.decomposition
#check Signature.pointed_integral
#check Signature.ising_not_integral
#check Signature.ising_not_pointed
#check Signature.square_pointed
#check Signature.pointed_intersection
#check WZW.TypeB.Progression.pointed_away
#check WZW.TypeB.Progression.prime_test
#check WZW.TypeB.Progression.prime_intersection
#check WZW.TypeB.Progression.prime_range
#check WZW.TypeB.Progression.prime_subgroup
#check WZW.TypeB.Progression.decomposition

-- Remark 6.9 through Proposition 6.11, with a representative for each primary class.
#check TorsionParity.square_one
#check TorsionParity.sign
#check Signature.Pointed.gauss
#check Signature.Pointed.marked_gauss
#check Signature.Pointed.odd_charge
#check Signature.Pointed.product_pointed
#check Signature.Pointed.Presents.add
#check Signature.Pointed.Presents.neg
#check Signature.Pointed.presents_zero
#check Signature.Pointed.presents_iff
#check Signature.Pointed.Presents.split
#check Signature.Pointed.Presents.coprime
#check Signature.Pointed.Presents.signature
#check Signature.Pointed.phase_add
#check Signature.Pointed.ker_iff
#check Signature.Pointed.Presents.odd
#check Signature.Pointed.Presents.primary
#check Signature.Pointed.Atom.cancel
#check Signature.Pointed.Atom.unique
#check Signature.Pointed.Atom.order
#check Signature.Pointed.Atom.trivial_signature
#check Signature.Pointed.Atom.pair
#check Signature.Pointed.paired_ker
#check Signature.Pointed.paired_pointed
#check Signature.Pointed.primary_alternative
#check Signature.Pointed.paired_or_single
#check Signature.Pointed.kernel
#check Signature.Pointed.primary_injective

-- Realize all primary involutions by norm planes and identify the Ising power at 2.
#check MetricNormPlane.norm_formula
#check MetricNormPlane.polarization_add
#check MetricNormPlane.anisotropic
#check MetricNormPlane.gauss
#check MetricNormPlane.sum_form
#check MetricNormPlane.metric
#check Signature.Pointed.twist
#check Signature.Pointed.realize
#check Signature.Pointed.plane
#check Signature.Pointed.Presents.disjoint
#check Signature.Pointed.primary_spec
#check Signature.Pointed.atom
#check Signature.Pointed.primary_inj
#check Signature.Pointed.primary_characterization
#check Signature.Pointed.primary_two
#check Signature.Pointed.primary_kernel
#check Signature.Pointed.infinite_kernel
