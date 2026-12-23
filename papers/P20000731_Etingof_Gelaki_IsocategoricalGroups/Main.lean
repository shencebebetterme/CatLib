/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:15:04 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalChoices
public import CatLib.Models.FiniteGroupRepresentations.AffineSymplecticExample
public import CatLib.Models.FiniteGroupRepresentations.CategoricalRigidity
public import CatLib.GroupTheory.Weil.Intertwiners
public import CatLib.GroupTheory.Weil.Pseudosymplectic
public import CatLib.GroupTheory.Weil.OrthogonalObstruction

/-! # Isocategorical groups

Pavel Etingof and Shlomo Gelaki,
[arXiv:math/0007196](https://arxiv.org/abs/math/0007196).
-/

open CatLib CatLib.FiniteGroupRepresentations

#check Isocategorical
#check Isocategorical.card_eq

-- Section 3. Recover the normal abelian subgroup directly from the symmetry.
#check Crossing.Degree
#check Crossing.formula
#check Crossing.sum_part
#check Crossing.part_degree
#check Crossing.Degree.tensor
#check Crossing.Degree.translate
#check Crossing.Degree.unique
#check Crossing.support
#check Crossing.weight_act
#check Crossing.skew
#check Crossing.perfect
#check Crossing.invariant
#check Crossing.trace_interchange
#check Crossing.alternating
#check Crossing.transported
#check Crossing.transported_trace
#check Crossing.transported_alternating

open Isocategorical Isocategorical.Datum

-- The cochain construction, equations (1)–(3).
#check Datum
#check Datum.act_R
#check Datum.exists_system
#check Datum.System.correction_spec
#check Datum.System.equation_two
#check Datum.System.cocycle
#check Datum.System.label_mul
#check Datum.System.inclusion
#check Datum.System.card
#check Datum.sum_proj
#check Datum.proj_weight
#check Datum.Weight.proj

-- Theorem 1.3(1), including the explicit comparison on each weight space.
#check Datum.System.on_weight
#check Datum.System.operator_subgroup
#check Datum.System.functor
#check Datum.System.tensor_apply
#check Datum.System.tensorIso
#check Datum.System.isocategorical

-- Choice independence in H² and on the underlying group.
#check Datum.System.scalar_change
#check Datum.System.class_independent
#check Datum.System.group_independent

-- Theorem 1.3(2), from an arbitrary tensor equivalence.
#check Tannaka.group_unique
#check Isocategorical.recovered
#check Isocategorical.interchange
#check Isocategorical.braided
#check Isocategorical.group_recovered
#check Datum.card_square
#check Datum.card_two
#check Datum.two_group
#check Datum.reduced
#check Datum.System.raised_correction
#check Datum.System.reduce_correction
#check Datum.System.reduction
#check Isocategorical.presentation
#check Isocategorical.classification

-- Corollary 1.4.
#check Isocategorical.Rigid
#check Isocategorical.obstruction
#check Isocategorical.rigid_of_four_not_dvd
#check Isocategorical.rigid_of_simple

-- Section 4. A transvection proof of Theorems 4.1 and 1.2.
#check BinarySymplectic.transvection
#check BinarySymplectic.commute
#check BinarySymplectic.Lift.axis
#check BinarySymplectic.Lift.off_axis
#check BinarySymplectic.no_lift
#check BinarySymplectic.datum
#check BinarySymplectic.factor_cocycle
#check BinarySymplectic.nonzero_class
#check BinarySymplectic.injective_on_linear
#check BinarySymplectic.not_isomorphic
#check BinarySymplectic.example_of_card
#check BinarySymplectic.hyperbolic
#check BinarySymplectic.preserves_iff
#check BinarySymplectic.affine_example

-- Proposition 6.1, the Weil representation.
#check BinarySymplectic.Weil.rho_mul
#check BinarySymplectic.Weil.commutator
#check BinarySymplectic.Weil.trace_zero
#check BinarySymplectic.Weil.dim
#check BinarySymplectic.Weil.independent
#check BinarySymplectic.Weil.basis
#check BinarySymplectic.Weil.system_j
#check BinarySymplectic.Weil.phase_product
#check BinarySymplectic.Weil.phase_mul
#check BinarySymplectic.Weil.lift_rho
#check BinarySymplectic.Weil.projective
#check BinarySymplectic.Weil.defect_spec
#check BinarySymplectic.Weil.shift_rho
#check BinarySymplectic.Weil.intertwine
#check BinarySymplectic.Weil.shift_unique
#check BinarySymplectic.Weil.weil_unique
#check BinarySymplectic.Weil.shift_mul
#check BinarySymplectic.Weil.weil_shift
#check BinarySymplectic.Weil.weil_mul
#check BinarySymplectic.Weil.weil_split

-- Proposition 6.3 and the orthogonal preimage in section 6.4.
#check BinarySymplectic.Weil.center_iff
#check BinarySymplectic.Weil.induced
#check BinarySymplectic.Weil.autEquiv
#check BinarySymplectic.Weil.weil_comparison
#check BinarySymplectic.Weil.irreducible
#check BinarySymplectic.Weil.kernel
#check BinarySymplectic.Weil.centralProduct
#check BinarySymplectic.Weil.central_character
#check BinarySymplectic.Weil.inner
#check BinarySymplectic.Weil.inner_iff
#check BinarySymplectic.Weil.outerEquiv
#check BinarySymplectic.Weil.Ps
#check BinarySymplectic.Weil.stabilizer
#check BinarySymplectic.Weil.polar_lift
#check BinarySymplectic.Weil.quadratic_polar
#check BinarySymplectic.Weil.quadratic_mul
#check BinarySymplectic.Weil.quadratic_action

-- Remark 6.4, nonsplitting in every dimension at least three.
#check BinarySymplectic.Weil.reflection
#check BinarySymplectic.Weil.axis_phase
#check BinarySymplectic.Weil.perpendicular_phase
#check BinarySymplectic.Weil.obstruction
#check BinarySymplectic.Weil.orthogonal_nonsplit
#check BinarySymplectic.Weil.includeVector_injective
#check BinarySymplectic.Weil.restrict_exact
#check BinarySymplectic.Weil.restrict_onto
#check BinarySymplectic.Weil.ps_nonsplit
