/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:15:06 +08:00
-/
module

import CatLib.GroupTheory.IsocategoricalChoices
import CatLib.Models.FiniteGroupRepresentations.AffineSymplecticExample
import CatLib.Models.FiniteGroupRepresentations.CategoricalRigidity
import CatLib.GroupTheory.Weil.Intertwiners
import CatLib.GroupTheory.Weil.Pseudosymplectic
import CatLib.GroupTheory.Weil.OrthogonalObstruction

/-! # Isocategorical groups

Pavel Etingof and Shlomo Gelaki,
[arXiv:math/0007196](https://arxiv.org/abs/math/0007196).
-/

open CatLib CatLib.FiniteGroupRepresentations

#print axioms Isocategorical
#print axioms Isocategorical.card_eq

-- Section 3. Recover the normal abelian subgroup directly from the symmetry.
#print axioms Crossing.Degree
#print axioms Crossing.formula
#print axioms Crossing.sum_part
#print axioms Crossing.part_degree
#print axioms Crossing.Degree.tensor
#print axioms Crossing.Degree.translate
#print axioms Crossing.Degree.unique
#print axioms Crossing.support
#print axioms Crossing.weight_act
#print axioms Crossing.skew
#print axioms Crossing.perfect
#print axioms Crossing.invariant
#print axioms Crossing.trace_interchange
#print axioms Crossing.alternating
#print axioms Crossing.transported
#print axioms Crossing.transported_trace
#print axioms Crossing.transported_alternating

open Isocategorical Isocategorical.Datum

-- The cochain construction, equations (1)–(3).
#print axioms Datum
#print axioms Datum.act_R
#print axioms Datum.exists_system
#print axioms Datum.System.correction_spec
#print axioms Datum.System.equation_two
#print axioms Datum.System.cocycle
#print axioms Datum.System.label_mul
#print axioms Datum.System.inclusion
#print axioms Datum.System.card
#print axioms Datum.sum_proj
#print axioms Datum.proj_weight
#print axioms Datum.Weight.proj

-- Theorem 1.3(1), including the explicit comparison on each weight space.
#print axioms Datum.System.on_weight
#print axioms Datum.System.operator_subgroup
#print axioms Datum.System.functor
#print axioms Datum.System.tensor_apply
#print axioms Datum.System.tensorIso
#print axioms Datum.System.isocategorical

-- Choice independence in H² and on the underlying group.
#print axioms Datum.System.scalar_change
#print axioms Datum.System.class_independent
#print axioms Datum.System.group_independent

-- Theorem 1.3(2), from an arbitrary tensor equivalence.
#print axioms Tannaka.group_unique
#print axioms Isocategorical.recovered
#print axioms Isocategorical.interchange
#print axioms Isocategorical.braided
#print axioms Isocategorical.group_recovered
#print axioms Datum.card_square
#print axioms Datum.card_two
#print axioms Datum.two_group
#print axioms Datum.reduced
#print axioms Datum.System.raised_correction
#print axioms Datum.System.reduce_correction
#print axioms Datum.System.reduction
#print axioms Isocategorical.presentation
#print axioms Isocategorical.classification

-- Corollary 1.4.
#print axioms Isocategorical.Rigid
#print axioms Isocategorical.obstruction
#print axioms Isocategorical.rigid_of_four_not_dvd
#print axioms Isocategorical.rigid_of_simple

-- Section 4. A transvection proof of Theorems 4.1 and 1.2.
#print axioms BinarySymplectic.transvection
#print axioms BinarySymplectic.commute
#print axioms BinarySymplectic.Lift.axis
#print axioms BinarySymplectic.Lift.off_axis
#print axioms BinarySymplectic.no_lift
#print axioms BinarySymplectic.datum
#print axioms BinarySymplectic.factor_cocycle
#print axioms BinarySymplectic.nonzero_class
#print axioms BinarySymplectic.injective_on_linear
#print axioms BinarySymplectic.not_isomorphic
#print axioms BinarySymplectic.example_of_card
#print axioms BinarySymplectic.hyperbolic
#print axioms BinarySymplectic.preserves_iff
#print axioms BinarySymplectic.affine_example

-- Proposition 6.1, the Weil representation.
#print axioms BinarySymplectic.Weil.rho_mul
#print axioms BinarySymplectic.Weil.commutator
#print axioms BinarySymplectic.Weil.trace_zero
#print axioms BinarySymplectic.Weil.dim
#print axioms BinarySymplectic.Weil.independent
#print axioms BinarySymplectic.Weil.basis
#print axioms BinarySymplectic.Weil.system_j
#print axioms BinarySymplectic.Weil.phase_product
#print axioms BinarySymplectic.Weil.phase_mul
#print axioms BinarySymplectic.Weil.lift_rho
#print axioms BinarySymplectic.Weil.projective
#print axioms BinarySymplectic.Weil.defect_spec
#print axioms BinarySymplectic.Weil.shift_rho
#print axioms BinarySymplectic.Weil.intertwine
#print axioms BinarySymplectic.Weil.shift_unique
#print axioms BinarySymplectic.Weil.weil_unique
#print axioms BinarySymplectic.Weil.shift_mul
#print axioms BinarySymplectic.Weil.weil_shift
#print axioms BinarySymplectic.Weil.weil_mul
#print axioms BinarySymplectic.Weil.weil_split

-- Proposition 6.3 and the orthogonal preimage in section 6.4.
#print axioms BinarySymplectic.Weil.center_iff
#print axioms BinarySymplectic.Weil.induced
#print axioms BinarySymplectic.Weil.autEquiv
#print axioms BinarySymplectic.Weil.weil_comparison
#print axioms BinarySymplectic.Weil.irreducible
#print axioms BinarySymplectic.Weil.kernel
#print axioms BinarySymplectic.Weil.centralProduct
#print axioms BinarySymplectic.Weil.central_character
#print axioms BinarySymplectic.Weil.inner
#print axioms BinarySymplectic.Weil.inner_iff
#print axioms BinarySymplectic.Weil.outerEquiv
#print axioms BinarySymplectic.Weil.Ps
#print axioms BinarySymplectic.Weil.stabilizer
#print axioms BinarySymplectic.Weil.polar_lift
#print axioms BinarySymplectic.Weil.quadratic_polar
#print axioms BinarySymplectic.Weil.quadratic_mul
#print axioms BinarySymplectic.Weil.quadratic_action

-- Remark 6.4, nonsplitting in every dimension at least three.
#print axioms BinarySymplectic.Weil.reflection
#print axioms BinarySymplectic.Weil.axis_phase
#print axioms BinarySymplectic.Weil.perpendicular_phase
#print axioms BinarySymplectic.Weil.obstruction
#print axioms BinarySymplectic.Weil.orthogonal_nonsplit
#print axioms BinarySymplectic.Weil.includeVector_injective
#print axioms BinarySymplectic.Weil.restrict_exact
#print axioms BinarySymplectic.Weil.restrict_onto
#print axioms BinarySymplectic.Weil.ps_nonsplit
