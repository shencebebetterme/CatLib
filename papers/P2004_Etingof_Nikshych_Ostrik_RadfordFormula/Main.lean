/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.Radford
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison
public import CatLib.TensorCategory.Distinguished.FactorizableUnimodular
public import CatLib.TensorCategory.Distinguished.BraidedRadfordComparison
public import CatLib.TensorCategory.Distinguished.RadfordPeriod
public import CatLib.TensorCategory.Distinguished.DoubleDual

/-! # An analogue of Radford’s S⁴-formula for finite tensor categories

Pavel Etingof, Dmitri Nikshych and Victor Ostrik (2004). [Source](https://arxiv.org/abs/math/0404504v1)

Compare double duals over any field and deduce finite order, transparency and factorizable unimodularity.

[Paper 46 · scope and proofs](../../docs/papers/Foundations.md#p46)
-/

open CategoryTheory CatLib

#check Radford.isomorphism
#check Radford.isomorphismMonoidal
#check Radford.isomorphism_unit
#check Radford.exists_power_monoidal
#check IsProjectiveCover.scalar_top_socle_of_split
#check IsProjectiveCover.top_split
#check IsDistinguishedObject.scalars
#check IsDistinguishedObject.coevaluation_iso_of_projective_ranks
#check IsDistinguishedObject.finrank_end
#check IsDistinguishedObject.finrank_hom
#check IsDistinguishedObject.isTensorInvertible
#check IsDistinguishedObject.doubleDual_simple_iso
#check Radford.pairing
#check Radford.distinguished_centralizes
#check Radford.isomorphism_drinfeld
#check Radford.exists_period
#check Radford.doubleDualOrder_dvd_twice
#check FusionCenter.isUnimodular_of_isFactorizable
#check FusionCenter.simple_iso_unit_of_factorizable
