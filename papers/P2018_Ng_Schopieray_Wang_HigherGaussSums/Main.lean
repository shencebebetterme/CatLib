/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.HigherGaussGalois
public import CatLib.Modular.LocalHigherCharge
public import CatLib.Modular.TannakianGaussSum
public import CatLib.Modular.CenterHigherCharge
public import CatLib.FusionCategory.Witt.HigherCharge

/-! # Higher Gauss sums of modular categories

Siu-Hung Ng, Andrew Schopieray and Yilong Wang (2018). [Source](https://arxiv.org/abs/1812.11234v2)

Prove Galois identities in signed degrees, compute higher phases for centers and local modules, and prove Witt invariance at coprime indices.

[Paper 69 · scope and proofs](../../docs/papers/Topology.md#p69)
-/

open CatLib CatLib.FusionCenter

-- Theorem 4.1, equation (4.10), nonnegative indices and nonvanishing.
#check galois_normalized_weight
#check higherGaussSum_galois
#check higherGaussSum_ne_zero_of_coprime

-- Propositions 3.3 and 3.4. Signed indices and the regular indicator.
#check integerGaussSum
#check integerGaussSum_neg
#check higherCentralCharge
#check signedRegularIndicator
#check integerGaussSum_indicator
#check integerGaussSum_center

-- Theorem 4.1, equations (4.10) and (4.11).
#check integerGaussSum_galois
#check modularIndicator_galois
#check inverse_power_automorphism
#check integerGaussSum_ne_zero

-- Theorem 4.4, equations (4.16) through (4.19).
#check center_integerGaussSum_galois
#check signedRegularIndicator_galois
#check higherCentralCharge_center_mul
#check higherGaussSum_center_coprime
#check higherCentralCharge_center

-- Theorem 5.6. Tannakian subgroups of premodular categories.
#check LocalModules.Pointed.translate_branch
#check LocalModules.Pointed.phase_branch
#check LocalModules.Pointed.restrict_sum
#check LocalModules.Pointed.integerGaussSum_pointed
#check LocalModules.Pointed.pointed_dimension
#check Deequivariantization.functionAlgebra_pointed
#check Deequivariantization.higherGaussSum_tannakian

-- Theorem 5.8. Ribbon algebras in modular categories.
#check LocalModules.local_twist_occurs
#check LocalModules.local_level_dvd
#check LocalModules.galois_vacuum_twist
#check LocalModules.integerGaussSum_restriction
#check LocalModules.higherCharge_restriction

-- Theorem 6.1. Positive ribbons on Witt-equivalent categories.
#check Witt.Model.integerGaussSum_normalized
#check Witt.higherCharge_eq_of_class_eq
