/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:05:07 +08:00
-/
import CatLib.FusionCategory.Dimension.DominantGlobalIndex
import CatLib.FusionCategory.SmallGlobal.Six
import CatLib.FusionCategory.SmallGlobal.Dihedral
import CatLib.FusionCategory.SmallGlobal.Rows
import CatLib.FusionCategory.SmallGlobal.ModularEight
import CatLib.FusionCategory.SmallGlobal.SuperEight
import CatLib.FusionCategory.SmallGlobal.Nine
import CatLib.FusionCategory.SmallGlobal.CubicSigns
import CatLib.FusionCategory.SmallGlobal.CubicData
import CatLib.FusionCategory.SmallGlobal.CubicPaths
import CatLib.FusionCategory.SmallGlobal.CubicSkein
import CatLib.FusionCategory.SmallGlobal.CubicOrbit
import CatLib.Models.OddBTwo.Uniqueness
import CatLib.FusionCategory.SmallGlobal.SuperTen

/-! # Global dimension divisibility without a pivotal structure -/

open CategoryTheory CatLib FusionCenter

variable {C D : Type*} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]

example (S : ClosedSimpleClasses ℂ C) :
    IsIntegral ℤ ((⊤ : ClosedSimpleClasses ℂ C).categoricalDim / S.categoricalDim) :=
  S.categoricalIndex_isIntegral

example (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Monoidal] (dom : IsDominant F) :
    IsIntegral ℤ ((⊤ : ClosedSimpleClasses ℂ C).categoricalDim /
      (⊤ : ClosedSimpleClasses ℂ D).categoricalDim) := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  rw [ClosedSimpleClasses.categoricalDim_top (simpleDoubleDualIso ℂ),
    ClosedSimpleClasses.categoricalDim_top (simpleDoubleDualIso ℂ)]
  exact dom.globalIndex_isIntegral F _ _

#print axioms ClosedSimpleClasses.restrictedTransfer_comp
#print axioms ClosedSimpleClasses.restrictedTransfer_square
#print axioms ClosedSimpleClasses.restrictedTransfer_trace
#print axioms ClosedSimpleClasses.restrictedCodegree_quotient
#print axioms ClosedSimpleClasses.pivotalIndex_isIntegral
#print axioms ClosedSimpleClasses.globalIndex_isIntegral
#print axioms ClosedSimpleClasses.categoricalIndex_isIntegral
#print axioms ClosedSimpleClasses.intrinsicIndex_isIntegral
#print axioms globalLagrange
#print axioms HaveEquivalentCenters.globalDimension
#print axioms IsDominant.globalIndex_isIntegral

-- Theorems 4.14 and 4.2. Spherical dimension six and seven.
#print axioms Codegree.joint_degree_bound
#print axioms SmallGlobal.bounds
#print axioms SmallGlobal.quadratic
#print axioms SmallGlobal.discriminant
#print axioms SmallGlobal.quadratic_sum
#print axioms SmallGlobal.six
#print axioms SmallGlobal.seven

-- Proposition 4.1. The nonpointed family extends to dimension twice an odd prime.
#print axioms SmallGlobal.integral_twice_prime
#print axioms SmallGlobal.weak_eq
#print axioms SmallGlobal.integral_six
#print axioms SmallGlobal.nonunit_degree
#print axioms SmallGlobal.two_units
#print axioms SmallGlobal.proper_le_units
#print axioms slight_or_center_tannakian
#print axioms SmallGlobal.center_eq
#print axioms SmallGlobal.symmetrizable
#print axioms PrimeProduct.dihedral_of_twice_prime
#print axioms FiniteGroupRepresentations.equivalent_of_iso
#print axioms SmallGlobal.dihedral
#print axioms SmallGlobal.premodular_six

-- Corollary 4.7. Weak integrality at eight, without braiding.
#print axioms Codegree.prime_power_exponent
#print axioms SmallGlobal.prime_power_level
#print axioms SmallGlobal.radical_dvd
#print axioms SmallGlobal.eight_field
#print axioms SmallGlobal.eight_radical
#print axioms SmallGlobal.weight_upper
#print axioms SmallGlobal.weight_unique
#print axioms SmallGlobal.eight_mass
#print axioms SmallGlobal.eight_moments
#print axioms SmallGlobal.four_rows
#print axioms SmallGlobal.exclude_large
#print axioms SmallGlobal.exclude_small
#print axioms SmallGlobal.eight

-- Theorem 4.6 and Corollary 4.7.
#print axioms SmallGlobal.fp_eight
#print axioms SmallGlobal.not_simple_eight
#print axioms SmallGlobal.nonintegral_eight
#print axioms SmallGlobal.eight_rules
#print axioms SmallGlobal.modular_eight
#print axioms FusionGrading.braidedIsing_of_four_nonpointed

-- Lemma 4.4.
#print axioms SmallGlobal.spin_dual
#print axioms SmallGlobal.spin_subcategory
#print axioms SmallGlobal.spin_factor
#print axioms SmallGlobal.super_eight

-- Theorem 4.8 through the self-dual modular rank-six alternative.
#print axioms integer_dvd_of_algebraic_dvd
#print axioms prime_power_sum_dvd
#print axioms even_square_sum_of_zero
#print axioms Codegree.independent_rows
#print axioms Codegree.row_bound
#print axioms Codegree.self_dual_of_full_real
#print axioms Codegree.full_unit_column
#print axioms SmallGlobal.nine_field
#print axioms SmallGlobal.nine_trace
#print axioms SmallGlobal.nine_columns
#print axioms SmallGlobal.nine_rank_le
#print axioms SmallGlobal.nine_rank
#print axioms SmallGlobal.nine

-- Theorem 4.8. The two signed orbits and the cubic block.
#print axioms SmallGlobal.nine_cycle
#print axioms SmallGlobal.Cubic.exists_frame
#print axioms SmallGlobal.Cubic.Frame.labels
#print axioms SmallGlobal.Cubic.Frame.signed
#print axioms SmallGlobal.Cubic.Frame.q_sum
#print axioms SmallGlobal.Cubic.Frame.q_sq
#print axioms SmallGlobal.Cubic.Frame.q_prod
#print axioms SmallGlobal.Cubic.Frame.entry_AA
#print axioms SmallGlobal.Cubic.Frame.entry_AB
#print axioms SmallGlobal.Cubic.Frame.entry_BB
#print axioms SmallGlobal.Cubic.Frame.multiplicity
#print axioms SmallGlobal.Cubic.Frame.bottom_one
#print axioms SmallGlobal.Cubic.Frame.negative

-- Theorem 4.8. Both modular matrices up to a common Galois conjugation.
#print axioms SmallGlobal.Cubic.Frame.cubic
#print axioms SmallGlobal.Cubic.Frame.root_small
#print axioms SmallGlobal.Cubic.Frame.table
#print axioms SmallGlobal.Cubic.table_of_nine
#print axioms SmallGlobal.Cubic.expansion
#print axioms SmallGlobal.Cubic.Table.square
#print axioms SmallGlobal.Cubic.Table.pair
#print axioms SmallGlobal.Cubic.Table.balance_square
#print axioms SmallGlobal.Cubic.Table.balance_pair
#print axioms SmallGlobal.Cubic.Table.ratio
#print axioms SmallGlobal.Cubic.Table.primitive
#print axioms SmallGlobal.Cubic.Table.twists
#print axioms SmallGlobal.Cubic.Green.root
#print axioms SmallGlobal.Cubic.Green.powers
#print axioms SmallGlobal.Cubic.Green.compare
#print axioms SmallGlobal.Cubic.Green.data

-- Theorem 4.8. The braid tower of the dimension-nine generator.
#print axioms BraidTower.spectral
#print axioms BraidTower.annulus
#print axioms BraidTower.TwoPaths.mixes
#print axioms BraidTower.old_block
#print axioms BraidTower.full
#print axioms SmallGlobal.Cubic.Table.first
#print axioms SmallGlobal.Cubic.Table.second
#print axioms SmallGlobal.Cubic.Table.mult
#print axioms SmallGlobal.Cubic.Table.twist
#print axioms SmallGlobal.Cubic.Table.separate
#print axioms SmallGlobal.Cubic.Table.occurs
#print axioms SmallGlobal.Cubic.Table.connected
#print axioms SmallGlobal.Cubic.Table.covers
#print axioms SmallGlobal.Cubic.Table.selfDual
#print axioms SmallGlobal.Cubic.Table.multiplicityFree
#print axioms SmallGlobal.Cubic.Table.full

-- Theorem 4.8. Cubic relation and comparison of the towers.
#print axioms BraidTower.LocalRule.sandwich
#print axioms BraidTower.LocalRule.slide_g
#print axioms BraidTower.Step.again
#print axioms BraidTower.Both.joint
#print axioms BraidTower.Both.traces
#print axioms BraidTower.Both.total
#print axioms BraidTower.Both.unique
#print axioms BraidTower.Both.equiv
#print axioms BraidTower.Both.graph
#print axioms BraidTower.Both.composition
#print axioms SmallGlobal.Cubic.Table.q_zero
#print axioms SmallGlobal.Cubic.Table.q_one
#print axioms SmallGlobal.Cubic.Table.spectrum
#print axioms SmallGlobal.Cubic.Table.parameters_active
#print axioms SmallGlobal.Cubic.Table.eigen
#print axioms SmallGlobal.Cubic.Table.quad
#print axioms SmallGlobal.Cubic.Table.skein
#print axioms SmallGlobal.Cubic.Table.spans

-- Theorem 4.8. Recognition from the tower and categorical uniqueness.
#print axioms SumGenerators.Generator.extendIso
#print axioms SumGenerators.Generator.equivalence
#print axioms TensorLink.Covers.tensorator
#print axioms TensorLink.Triple.braided
#print axioms TensorLink.Blocks.braided
#print axioms BraidTower.Place.graph
#print axioms BraidTower.Strands.Cross.double
#print axioms BraidTower.Strands.Cross.shift
#print axioms BraidTower.Strands.unit_four
#print axioms BraidTower.Strands.blocks
#print axioms BraidTower.recognition
#print axioms SmallGlobal.Cubic.conjugate_twist
#print axioms SmallGlobal.Cubic.Table.conjugate_exists
#print axioms SmallGlobal.Cubic.Table.equivalent
#print axioms SmallGlobal.Cubic.Table.orbit
#print axioms SmallGlobal.Cubic.single_orbit

-- Theorem 4.8. Type B₂ at odd wall nine, adjoint sector.
#print axioms OddBTwo.alcove
#print axioms OddBTwo.denominator_ne
#print axioms OddBTwo.dimension_table
#print axioms OddBTwo.twist_table
#print axioms OddBTwo.global
#print axioms OddBTwo.Model.size
#print axioms OddBTwo.Model.global_dim
#print axioms OddBTwo.Model.nonpointed
#print axioms OddBTwo.Model.modular
#print axioms OddBTwo.modelOfTable
#print axioms OddBTwo.realize
#print axioms OddBTwo.classification
#print axioms OddBTwo.perfect_of_four
#print axioms OddBTwo.Model.perfect
#print axioms OddBTwo.Model.adjoint
#print axioms OddBTwo.yu
#print axioms OddBTwo.Model.normalized
#print axioms OddBTwo.Model.unique

-- Lemmas 4.10 and 4.11, Theorem 4.12 and Corollary 4.13.
#print axioms Codegree.prime_dvd_dimension
#print axioms CyclotomicProjection.even_conductor
#print axioms SmallGlobal.anti_trace
#print axioms SmallGlobal.ten_conductor
#print axioms SmallGlobal.ten_degree
#print axioms SmallGlobal.ten_involution
#print axioms SmallGlobal.paired_places
#print axioms SmallGlobal.short_support
#print axioms SmallGlobal.places_orthogonal
#print axioms SmallGlobal.places_positive
#print axioms SmallGlobal.ten_field
#print axioms SmallGlobal.ten_radical
#print axioms SmallGlobal.golden_moments
#print axioms SmallGlobal.golden_rank
#print axioms SmallGlobal.ten_rank
#print axioms Codegree.braided_commute
#print axioms Codegree.braided_rows
#print axioms SmallGlobal.weight_low
#print axioms SmallGlobal.ten_weight
#print axioms SmallGlobal.golden_weight
#print axioms SmallGlobal.ten_mass
#print axioms SmallGlobal.trace_cost
#print axioms SmallGlobal.golden_entry
#print axioms dimension_index
#print axioms SmallGlobal.golden_of_trace
#print axioms golden_adjoint
#print axioms Fibonacci.golden_factor
#print axioms SmallGlobal.GoldenFactor.exact
#print axioms SmallGlobal.GoldenFactor.product
#print axioms SmallGlobal.GoldenFactor.card
#print axioms SmallGlobal.ten_first
#print axioms SmallGlobal.second_factor
#print axioms SmallGlobal.ten_pair
#print axioms SmallGlobal.MixedTen.decomposition
#print axioms SmallGlobal.MixedTen.modular
#print axioms SmallGlobal.MixedTen.perron
#print axioms SmallGlobal.ten_mixed
#print axioms SmallGlobal.premodular_ten
#print axioms SmallGlobal.pointed_prime_subcategory
#print axioms SmallGlobal.not_simple_ten
#print axioms SmallGlobal.modular_ten
#print axioms SmallGlobal.MixedTen.super
#print axioms SmallGlobal.super_ten
