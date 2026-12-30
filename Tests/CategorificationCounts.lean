/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:46:38 +08:00
-/
import CatLib.Classification.SmallRankCounts

/-! # Actual equivalence classes of unnumbered fusion categories -/

universe u v

open CatLib LowRankModular CategoryTheory FusionTable

example : Fintype.card Row = 14 := row_card

example : FusionModel.rankCounts.{u,v} 2 = (4,8,12) := RankTwo.counts
example : FusionModel.rankCounts.{u,v} 3 = (15,20,28) := RankThree.counts

example (M : FusionModel ℂ) (h : Nat.card (SimpleClass M.carrier) = 3) :
    ∃ a : RankThree.Model, Nonempty (Categorification
      (RankThree.table_laws a).basedRingData ℂ M.carrier) :=
  (RankThree.rank_iff_supported M).mp h

example : FusionModel.counts.{1,0} (fun P =>
    ∃ n, 2 ≤ n ∧ n ≤ 5 ∧ HasModularRule n P) = (43,98,158) :=
  categorification_total

example : (RankThree.entry .evenE6).counts = (4,0,0) :=
  RankThree.counts_of_rule .evenE6

example : categorificationCounts 4 = (18,50,94) ∧ categorificationCounts 5 = (13,23,27) :=
  exact_categorification_counts.2.2

#print axioms CatLib.RankTwo.counts
#print axioms CatLib.RankThree.counts
#print axioms CatLib.LowRankModular.categorification_total
