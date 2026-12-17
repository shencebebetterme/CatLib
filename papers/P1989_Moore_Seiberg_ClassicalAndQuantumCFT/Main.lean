/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Braiding
public import CatLib.FusionCategory.FusionChannels.Coherence
public import CatLib.FusionCategory.FusionChannels.Gauge
public import CatLib.FusionCategory.FusionMultiplicity.Extract
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Classical and quantum conformal field theory

Gregory Moore and Nathan Seiberg (1989). [Source](https://doi.org/10.1007/BF01238857)

Reconstruct braidings from multiplicity-free consistency equations on graded vector spaces.

[Paper 65 · scope and proofs](../../docs/papers/Topology.md#p65)
-/

open CatLib

-- Genus-zero consistency, (4.6)–(4.8). Recover a scalar pentagon,
-- change trivalent bases, and build coherent maps on graded objects.
#check FusionMultiplicity.Rules.Associativity.symbol_pentagon
#check FusionChannels.Recoupling.pentagon_gauge
#check FusionChannels.associator_pentagon
#check FusionChannels.Recoupling.braided
#check CategoryTheory.BraidedCategory.yang_baxter
