/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:05:04 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.DominantGlobalIndex
public import CatLib.FusionCategory.SmallGlobal.Six
public import CatLib.FusionCategory.SmallGlobal.Dihedral
public import CatLib.FusionCategory.SmallGlobal.Rows
public import CatLib.FusionCategory.SmallGlobal.ModularEight
public import CatLib.FusionCategory.SmallGlobal.SuperEight
public import CatLib.FusionCategory.SmallGlobal.Nine
public import CatLib.FusionCategory.SmallGlobal.CubicSigns
public import CatLib.FusionCategory.SmallGlobal.CubicData
public import CatLib.FusionCategory.SmallGlobal.CubicPaths
public import CatLib.FusionCategory.SmallGlobal.CubicSkein
public import CatLib.FusionCategory.SmallGlobal.CubicOrbit
public import CatLib.Models.OddBTwo.Uniqueness
public import CatLib.FusionCategory.SmallGlobal.SuperTen

/-! # Pre-modular fusion categories of small global dimensions

Zhiqiang Yu, [arXiv:2001.00785v2](https://arxiv.org/abs/2001.00785v2).
This reader covers the general Lagrange theorem and its functorial
consequence, and the small-dimension applications through ten. See the [guide](README.md).
-/

open CatLib

-- Theorem 3.1. Spherical transfer, descent and fully faithful functors.
#check ClosedSimpleClasses.restrictedTransfer_comp
#check ClosedSimpleClasses.restrictedTransfer_square
#check ClosedSimpleClasses.restrictedTransfer_trace
#check ClosedSimpleClasses.restrictedCodegree_quotient
#check ClosedSimpleClasses.pivotalIndex_isIntegral
#check ClosedSimpleClasses.globalIndex_isIntegral
#check ClosedSimpleClasses.categoricalIndex_isIntegral
#check ClosedSimpleClasses.intrinsicIndex_isIntegral
#check globalLagrange

-- Corollary 3.3. Dualization and invariance under center equivalence.
#check HaveEquivalentCenters.globalDimension
#check IsDominant.globalIndex_isIntegral

-- Theorems 4.14 and 4.2. Spherical dimension six and seven.
#check Codegree.joint_degree_bound
#check SmallGlobal.bounds
#check SmallGlobal.quadratic
#check SmallGlobal.discriminant
#check SmallGlobal.quadratic_sum
#check SmallGlobal.six
#check SmallGlobal.seven

-- Proposition 4.1. The nonpointed family extends to dimension twice an odd prime.
#check SmallGlobal.integral_twice_prime
#check SmallGlobal.weak_eq
#check SmallGlobal.integral_six
#check SmallGlobal.nonunit_degree
#check SmallGlobal.two_units
#check SmallGlobal.proper_le_units
#check slight_or_center_tannakian
#check SmallGlobal.center_eq
#check SmallGlobal.symmetrizable
#check PrimeProduct.dihedral_of_twice_prime
#check FiniteGroupRepresentations.equivalent_of_iso
#check SmallGlobal.dihedral
#check SmallGlobal.premodular_six

-- Corollary 4.7. Weak integrality at eight, without braiding.
#check Codegree.prime_power_exponent
#check SmallGlobal.prime_power_level
#check SmallGlobal.radical_dvd
#check SmallGlobal.eight_field
#check SmallGlobal.eight_radical
#check SmallGlobal.weight_upper
#check SmallGlobal.weight_unique
#check SmallGlobal.eight_mass
#check SmallGlobal.eight_moments
#check SmallGlobal.four_rows
#check SmallGlobal.exclude_large
#check SmallGlobal.exclude_small
#check SmallGlobal.eight

-- Theorem 4.6 and Corollary 4.7.
#check SmallGlobal.fp_eight
#check SmallGlobal.not_simple_eight
#check SmallGlobal.nonintegral_eight
#check SmallGlobal.eight_rules
#check SmallGlobal.modular_eight
#check FusionGrading.braidedIsing_of_four_nonpointed

-- Lemma 4.4.
#check SmallGlobal.spin_dual
#check SmallGlobal.spin_subcategory
#check SmallGlobal.spin_factor
#check SmallGlobal.super_eight

-- Theorem 4.8 through the self-dual modular rank-six alternative.
#check integer_dvd_of_algebraic_dvd
#check prime_power_sum_dvd
#check even_square_sum_of_zero
#check Codegree.independent_rows
#check Codegree.row_bound
#check Codegree.self_dual_of_full_real
#check Codegree.full_unit_column
#check SmallGlobal.nine_field
#check SmallGlobal.nine_trace
#check SmallGlobal.nine_columns
#check SmallGlobal.nine_rank_le
#check SmallGlobal.nine_rank
#check SmallGlobal.nine

-- Theorem 4.8. The two signed orbits and the cubic block.
#check SmallGlobal.nine_cycle
#check SmallGlobal.Cubic.exists_frame
#check SmallGlobal.Cubic.Frame.labels
#check SmallGlobal.Cubic.Frame.signed
#check SmallGlobal.Cubic.Frame.q_sum
#check SmallGlobal.Cubic.Frame.q_sq
#check SmallGlobal.Cubic.Frame.q_prod
#check SmallGlobal.Cubic.Frame.entry_AA
#check SmallGlobal.Cubic.Frame.entry_AB
#check SmallGlobal.Cubic.Frame.entry_BB
#check SmallGlobal.Cubic.Frame.multiplicity
#check SmallGlobal.Cubic.Frame.bottom_one
#check SmallGlobal.Cubic.Frame.negative

-- Theorem 4.8. Both modular matrices up to a common Galois conjugation.
#check SmallGlobal.Cubic.Frame.cubic
#check SmallGlobal.Cubic.Frame.root_small
#check SmallGlobal.Cubic.Frame.table
#check SmallGlobal.Cubic.table_of_nine
#check SmallGlobal.Cubic.expansion
#check SmallGlobal.Cubic.Table.square
#check SmallGlobal.Cubic.Table.pair
#check SmallGlobal.Cubic.Table.balance_square
#check SmallGlobal.Cubic.Table.balance_pair
#check SmallGlobal.Cubic.Table.ratio
#check SmallGlobal.Cubic.Table.primitive
#check SmallGlobal.Cubic.Table.twists
#check SmallGlobal.Cubic.Green.root
#check SmallGlobal.Cubic.Green.powers
#check SmallGlobal.Cubic.Green.compare
#check SmallGlobal.Cubic.Green.data

-- Theorem 4.8. The braid tower of the dimension-nine generator.
#check BraidTower.spectral
#check BraidTower.annulus
#check BraidTower.TwoPaths.mixes
#check BraidTower.old_block
#check BraidTower.full
#check SmallGlobal.Cubic.Table.first
#check SmallGlobal.Cubic.Table.second
#check SmallGlobal.Cubic.Table.mult
#check SmallGlobal.Cubic.Table.twist
#check SmallGlobal.Cubic.Table.separate
#check SmallGlobal.Cubic.Table.occurs
#check SmallGlobal.Cubic.Table.connected
#check SmallGlobal.Cubic.Table.covers
#check SmallGlobal.Cubic.Table.selfDual
#check SmallGlobal.Cubic.Table.multiplicityFree
#check SmallGlobal.Cubic.Table.full

-- Theorem 4.8. Cubic relation and comparison of the towers.
#check BraidTower.LocalRule.sandwich
#check BraidTower.LocalRule.slide_g
#check BraidTower.Step.again
#check BraidTower.Both.joint
#check BraidTower.Both.traces
#check BraidTower.Both.total
#check BraidTower.Both.unique
#check BraidTower.Both.equiv
#check BraidTower.Both.graph
#check BraidTower.Both.composition
#check SmallGlobal.Cubic.Table.q_zero
#check SmallGlobal.Cubic.Table.q_one
#check SmallGlobal.Cubic.Table.spectrum
#check SmallGlobal.Cubic.Table.parameters_active
#check SmallGlobal.Cubic.Table.eigen
#check SmallGlobal.Cubic.Table.quad
#check SmallGlobal.Cubic.Table.skein
#check SmallGlobal.Cubic.Table.spans

-- Theorem 4.8. Recognition from the tower and categorical uniqueness.
#check SumGenerators.Generator.extendIso
#check SumGenerators.Generator.equivalence
#check TensorLink.Covers.tensorator
#check TensorLink.Triple.braided
#check TensorLink.Blocks.braided
#check BraidTower.Place.graph
#check BraidTower.Strands.Cross.double
#check BraidTower.Strands.Cross.shift
#check BraidTower.Strands.unit_four
#check BraidTower.Strands.blocks
#check BraidTower.recognition
#check SmallGlobal.Cubic.conjugate_twist
#check SmallGlobal.Cubic.Table.conjugate_exists
#check SmallGlobal.Cubic.Table.equivalent
#check SmallGlobal.Cubic.Table.orbit
#check SmallGlobal.Cubic.single_orbit

-- Theorem 4.8. Type B₂ at odd wall nine, adjoint sector.
#check OddBTwo.alcove
#check OddBTwo.denominator_ne
#check OddBTwo.dimension_table
#check OddBTwo.twist_table
#check OddBTwo.global
#check OddBTwo.Model.size
#check OddBTwo.Model.global_dim
#check OddBTwo.Model.nonpointed
#check OddBTwo.Model.modular
#check OddBTwo.modelOfTable
#check OddBTwo.realize
#check OddBTwo.classification
#check OddBTwo.perfect_of_four
#check OddBTwo.Model.perfect
#check OddBTwo.Model.adjoint
#check OddBTwo.yu
#check OddBTwo.Model.normalized
#check OddBTwo.Model.unique

-- Lemmas 4.10 and 4.11, Theorem 4.12 and Corollary 4.13.
#check Codegree.prime_dvd_dimension
#check CyclotomicProjection.even_conductor
#check SmallGlobal.anti_trace
#check SmallGlobal.ten_conductor
#check SmallGlobal.ten_degree
#check SmallGlobal.ten_involution
#check SmallGlobal.paired_places
#check SmallGlobal.short_support
#check SmallGlobal.places_orthogonal
#check SmallGlobal.places_positive
#check SmallGlobal.ten_field
#check SmallGlobal.ten_radical
#check SmallGlobal.golden_moments
#check SmallGlobal.golden_rank
#check SmallGlobal.ten_rank
#check Codegree.braided_commute
#check Codegree.braided_rows
#check SmallGlobal.weight_low
#check SmallGlobal.ten_weight
#check SmallGlobal.golden_weight
#check SmallGlobal.ten_mass
#check SmallGlobal.trace_cost
#check SmallGlobal.golden_entry
#check dimension_index
#check SmallGlobal.golden_of_trace
#check golden_adjoint
#check Fibonacci.golden_factor
#check SmallGlobal.GoldenFactor.exact
#check SmallGlobal.GoldenFactor.product
#check SmallGlobal.GoldenFactor.card
#check SmallGlobal.ten_first
#check SmallGlobal.second_factor
#check SmallGlobal.ten_pair
#check SmallGlobal.MixedTen.decomposition
#check SmallGlobal.MixedTen.modular
#check SmallGlobal.MixedTen.perron
#check SmallGlobal.ten_mixed
#check SmallGlobal.premodular_ten
#check SmallGlobal.pointed_prime_subcategory
#check SmallGlobal.not_simple_ten
#check SmallGlobal.modular_ten
#check SmallGlobal.MixedTen.super
#check SmallGlobal.super_ten
