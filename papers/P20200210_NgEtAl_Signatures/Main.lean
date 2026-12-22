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

/-! # Higher central charges and Witt groups

Ng, Rowell, Wang and Zhang, arXiv:2002.03570v3.
The explicit conformal embedding input to the final consequences is
`WZW.TypeB.IsingRelation`. Signature separation does not use it.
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
#check Signature.superCat_class
#check Signature.cat_eq_fp

-- Section 4. Higher charges, the normalized transform and its kernel.
#check FusionCenter.ribbon_galois_normalized_twists
#check Signature.higher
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

-- Consequences conditional on the odd powers in (6.23).
#check WZW.TypeB.IsingRelation
#check WZW.TypeB.IsingRelation.order
#check WZW.TypeB.IsingRelation.roots
#check WZW.TypeB.IsingRelation.infinite_roots
#check WZW.TypeB.IsingRelation.super_rank

-- Toward (6.23). Braided reconstruction from the orthogonal vector graph.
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
