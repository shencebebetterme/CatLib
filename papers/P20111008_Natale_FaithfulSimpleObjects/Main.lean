/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:14:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorOrder

/-! # Faithful simple objects, orders and gradings of fusion categories

Sonia Natale, [arXiv:1110.1686v1](https://arxiv.org/abs/1110.1686v1).
See [proof coverage](README.md) for the scope and the positive-order convention.
-/

open CatLib

-- Theorem 2.1. Commutator closure and descent along the upper central series.
#check BasedRingData.mem_commutatorSupport_iff
#check BasedRingData.eq_univ_of_meets_degrees
#check IsTensorSubcategory.eq_top_of_meets_degrees
#check tensorGenerates_iff_degrees

-- Section 3. Faithfulness means generation as a tensor subcategory.
#check IsTensorGenerator
#check isTensorGenerator_iff_singleton
#check simpleTensorOrder_spec

-- Theorem 4.1. Orders, arbitrary generating families, and the singleton case.
#check FusionGrading.orderOf_dvd_of_unit_map
#check FusionGrading.degree_order_dvd
#check TensorGenerates.closure_degrees
#check IsTensorGenerator.zpowers_degree
#check IsTensorGenerator.universalCard_dvd
#check IsTensorGenerator.card_of_selfDual

-- Corollary 4.4(i), Theorem 4.7 and Proposition 4.8.
#check universalExponent_dvd
#check isTensorGenerator_iff_zpowers_degree
#check exists_simple_tensorGenerator_iff_isCyclic
#check TensorGenerates.exponent_dvd_lcm
#check TensorGenerates.exponent_dvd_two
