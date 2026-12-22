/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:05:04 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.DominantGlobalIndex
public import CatLib.FusionCategory.SmallGlobal.Six
public import CatLib.FusionCategory.SmallGlobal.Dihedral

/-! # Pre-modular fusion categories of small global dimensions

Zhiqiang Yu, [arXiv:2001.00785v2](https://arxiv.org/abs/2001.00785v2).
This reader covers the general Lagrange theorem and its functorial
consequence, and begins the small-dimension applications. See the [guide](README.md).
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
