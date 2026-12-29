/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:33:28 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Rules
public import CatLib.Classification.RankFive.Modular.Realizability

/-!
# Fusion rules underlying rank-five braided categories

The entries here are based rings. Different categories and even different
braidings on one category can determine the same entry. In particular
the cyclic group of order five occurs on both sides of the Müger dichotomy.
-/

@[expose] public section
namespace CatLib.RankFive
open FusionTable
set_option maxHeartbeats 800000

def degenerateModels : Finset Model := insert .adjointSU2Level8 integralModels

def braidedModels : Finset Model := degenerateModels ∪ modularModels

theorem model_counts :
    integralModels.card = 7 ∧ modularModels.card = 4 ∧
    degenerateModels.card = 8 ∧ braidedModels.card = 11 := by decide +kernel

theorem degenerate_inter_modular :
    degenerateModels ∩ modularModels = {.vecC5} := by decide +kernel

theorem excluded_models : Finset.univ \ braidedModels =
    {.tyC4, .lpr12, .lpr24, .izumiEquivariantization, .nearGroupKlein, .nearGroupC4} := by
  decide +kernel

theorem integral_inter_braided :
    integralTensorModels ∩ braidedModels = integralModels := by decide +kernel

end CatLib.RankFive
