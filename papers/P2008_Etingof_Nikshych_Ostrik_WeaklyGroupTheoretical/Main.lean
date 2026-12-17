/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.MoritaCriterion
public import CatLib.FusionCategory.Grading.NilpotentTower
public import CatLib.FusionCategory.Grading.PrimePowerSolvability

/-! # Weakly group-theoretical and solvable fusion categories

Pavel Etingof, Dmitri Nikshych and Victor Ostrik (2008). [Source](https://arxiv.org/abs/0809.3031v2)

Detect Morita equivalence by centers. Prove two-prime solvability for weakly group-theoretical inputs.

[Paper 29 · scope and proofs](../../docs/papers/Fusion.md#p29)
-/

open CatLib

-- Theorem 3.1. A braided equivalence of centers recovers a Morita witness.
#check LinearBraidedEquivalence.moritaOfCenters
#check categoricallyMoritaEquivalent_iff_equivalentCenters
-- Theorem 1.6 for prime powers over ℂ and the weakly group-theoretical case.
#check solvable_of_primePower
#check ClosedSimpleClasses.cyclicallyNilpotent_of_nilpotent_of_dvd
#check IsWeaklyGroupTheoreticalFusion.solvable_of_two_prime_dimension
