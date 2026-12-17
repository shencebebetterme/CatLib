/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.Radford
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison

/-! # An analogue of Radford’s S⁴-formula for finite tensor categories

Pavel Etingof, Dmitri Nikshych and Victor Ostrik (2004). [Source](https://arxiv.org/abs/math/0404504v1)

Compare the two double duals by monoidal conjugation with the distinguished object.

[Paper 46 · scope and proofs](../../docs/papers/Foundations.md#p46)
-/

open CategoryTheory CatLib

#check Radford.isomorphism
#check Radford.isomorphismMonoidal
#check Radford.isomorphism_unit
#check Radford.exists_power_monoidal
