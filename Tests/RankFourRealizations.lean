/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:27:26 +08:00
-/
module

public import CatLib.Classification.SmallRankRules
public import CatLib.Classification.RankFour.Counts

/-! # Realizations, separation and categorical counts in rank four -/

open CategoryTheory CatLib CatLib.RankFour

example (m : Model) : Nat.card (SimpleClass m.realization.C) = 4 ∧
    ∀ n : Model, n.Represents m.realization.C ↔ n = m :=
  ⟨m.rank_realization,fun n => n.represents_realization_iff m⟩

example : Nat.card (FusionModel.RuleClasses 4) = 15 :=
  FusionModel.small_rule_counts.2.2

example : (FusionModel.rankCounts 4).2 = (57,101) :=
  braided_ribbon_counts

#print axioms CatLib.RankFour.Model.represents_realization_iff
#print axioms CatLib.RankFour.simultaneous_maximum
#print axioms CatLib.FusionModel.small_rule_counts
#print axioms CatLib.RankFour.braided_ribbon_counts
#print axioms CatLib.LowRankModular.rule_count
