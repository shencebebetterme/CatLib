/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:02:12 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Diagonal
public import CatLib.FusionCategory.Sphericalization.RootFormula
public import CatLib.FusionCategory.Sphericalization.RootTower
public import CatLib.FusionCategory.Sphericalization.PivotCount
public import CatLib.FusionCategory.ModularHeight
public import CatLib.FusionCategory.Grading.SlopeRank

/-! # Pivotal height, root covers and modular data

Height zero detects sphericality, and infinite height detects the absence
of a pivotal structure. At finite height `r` the least slope order is `2 ^ r`.
-/

/-! ## Characters and the slope -/

-- The sign marks the universal grading of the sphericalization. A pivot
-- amounts to a character sending this mark to minus one.
#check CatLib.BalancedCover.grading_exact
#check CatLib.BalancedCover.pivotCharacterEquiv
#check CatLib.BalancedCover.pivotalSlope_eq_character
#check CatLib.pivotalHeight
#check CatLib.pivotalHeight_eq_zero_iff
#check CatLib.pivotalHeight_eq_top_iff
#check CatLib.pivotalHeight_le_iff
#check CatLib.pivotalHeight_dvd
#check CatLib.pivotalHeight_min_order
#check CatLib.pivotalHeight_exact_order
#check CatLib.pivotal_iff_signDegree
#check CatLib.spherical_iff_signDegree

/-! ## Realizing heights -/

-- The cyclic covers give a strictly increasing tower for nonpivotal input.
-- Diagonal condensation prescribes a second factor in the marked group.
#check CatLib.RootCover.height_eq_min
#check CatLib.RootCover.cyclicGrading_faithful
#check CatLib.RootCover.tower
#check CatLib.RootCover.tower_step
#check CatLib.RootCover.tower_filtration
#check CatLib.NegativeFiber.exists_equivalence
#check CatLib.BalancedCover.MarkedProduct.grading_sign
#check CatLib.BalancedCover.MarkedProduct.height

/-! ## Computing height from modular data -/

-- For a connected étale algebra in a modular category the nonzero
-- invertible rows of S times the multiplicity vector detect every slope order.
#check CatLib.ModularHeight.slopeOrders
#check CatLib.ModularHeight.two_pow_height
#check CatLib.ModularHeight.dimension_zero_of_nonspherical
#check CatLib.ModularHeight.exists_even
#check CatLib.ModularHeight.even_equivalence

/-! ## Rank bounds and gluing -/

-- The slope grading gives an intrinsic bound. For glued categories the
-- branch Gram matrix and one column of the right branching matrix
-- determine the rank and the available pivots.
#check CatLib.rank_lower_of_pivotalHeight
#check CatLib.Witt.Product.glue
#check CatLib.ModularHeight.branching
#check CatLib.ModularHeight.subalgebraGram
#check CatLib.ModularHeight.four_le
#check CatLib.CyclicMetric.squareOrder
