/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.PrescribedEvaluation
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.GoodReduction.Existence
public import CatLib.FusionCategory.GoodReduction.Valuation
public import CatLib.Models.TambaraYamagami.GoodReduction

/-! # Reductions of tensor categories modulo primes

Pavel Etingof and Shlomo Gelaki (2011). [Source](https://arxiv.org/abs/1102.2517v1)

Specialize a single associator model away from finitely many primes. Prescribed p-adic lifts remain open.

[Paper 33 · scope and proofs](../../docs/papers/Fusion.md#p33)
-/

open CatLib

-- Proposition 2.7 for common recoupling models. Pull back the duality
-- to obtain the two vacuum equations before specializing the matrices.
#check exists_normalized_pairing
#check FusionMultiplicity.Rules.Recoupling.vacuum_of_rigid
#check Categorification.recouplingPresentationLineIso
#check Categorification.table_eq_of_rigidForm
#check Categorification.specialize_away_from
#check FusionCategory.recouplingPresentation
#check FusionCategory.finite_bad_recoupling_primes
#check HasRecouplingReduction.valuation_fiber
-- Theorem 3.5, necessary direction for these reductions.
#check IsGroupTheoreticalFusion.goodPrime_simple_dimension
#check TambaraYamagami.goodPrime_iff
