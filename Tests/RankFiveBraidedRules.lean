/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:49:14 +08:00
-/
module

public import CatLib.Classification.RankFive.RuleCounts
public import CatLib.Classification.RankFive.RuleRecognition

/-! # Rank-five braided rule coverage, recognition and exact counts -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.RankFive
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

example {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (rank : Nat.card (SimpleClass C) = 5) :
    ∃! m, m ∈ braidedModels ∧ Relabels (categoryRule ℂ C) (table m) :=
  braided_classification rank

example {t : FusionTable 5} {u d} (h : t.Laws u d) :
    Nonempty (BraidedRealization.{1,0} ℂ h) ↔
      ∃! m, m ∈ braidedModels ∧ t.Isomorphic (table m) :=
  (braided_realization_iff h).trans model_match_iff

example : (∃ P : RibbonRealization.{1,0} ℂ (table_laws .vecC5),
    ¬ IsMugerNondegenerate P.C) ∧
    Nonempty (RibbonRealization.Modular.{1,0} (table_laws .vecC5)) := by
  rw [← mem_degenerateModels_iff, ← mem_modularModels_iff, ← Finset.mem_inter,
    degenerate_inter_modular]
  exact Finset.mem_singleton_self _

example : Nonempty (Realization.{1,0} ℂ (table_laws .tyC4)) ∧
    ¬ Nonempty (BraidedRealization.{1,0} ℂ (table_laws .tyC4)) :=
  ⟨realized_of_braided_or_ty (.inr rfl),by rw [← mem_braidedModels_iff]; decide⟩

example : Nat.card (Quotient (BraidedRankModel.ruleSetoid.{1,0} 5)) = 11 :=
  rule_counts.1

example : Nat.card (Quotient (BraidedRankModel.Degenerate.ruleSetoid.{0,1} 5)) = 8 :=
  rule_counts.2.1

example : Nat.card (Quotient (BraidedRankModel.Nondegenerate.ruleSetoid.{1,0} 5)) = 4 :=
  rule_counts.2.2

#print axioms CatLib.RankFive.braided_classification
#print axioms CatLib.RankFive.rule_counts
#print axioms CatLib.RankFive.braided_realization_iff
#print axioms CatLib.RankFive.degenerate_realization_iff
#print axioms CatLib.RankFive.modular_realization_iff
#print axioms CatLib.RankFive.realized_of_braided_or_ty
