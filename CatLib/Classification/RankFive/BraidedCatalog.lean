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

def integralModels : Finset Model := Finset.univ.image IntegralRule.model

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

/-- Uniqueness of a row applies also to coefficients on unlabeled simple objects. -/
theorem unique_model {I : Type*} {N : I → I → I → ℕ} {s : Finset Model}
    (h : ∃ m ∈ s, Relabels N (table m)) :
    ∃! m, m ∈ s ∧ Relabels N (table m) := by
  obtain ⟨m,mem,w⟩ := h
  exact ⟨m,⟨mem,w⟩,fun _ u => eq_of_isomorphic (u.2.symm.trans w)⟩

/-- Finite recognition by a list of models, with a unique matching entry when it succeeds. -/
theorem model_match_iff {s : Finset Model} {t : FusionTable 5} :
    (∃ m ∈ s, t.Isomorphic (table m)) ↔ ∃! m, m ∈ s ∧ t.Isomorphic (table m) :=
  ⟨fun h => unique_model (N := t) h,ExistsUnique.exists⟩

end CatLib.RankFive
