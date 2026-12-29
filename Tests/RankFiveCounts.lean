/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:39:59 +08:00
-/
module

import CatLib.Classification.RankFive.Counts
import CatLib.Classification.RankFour.Counts

/-! # Total braided and ribbon counts without nondegeneracy -/

noncomputable section
open CatLib

example : (RankFive.entry .repS4).counts.2 = (2,2) :=
  RankFive.braidedCounts_of_rule .repS4

example : (RankFive.entry .nearGroupC4).counts.2 = (0,0) :=
  RankFive.braidedCounts_of_rule .nearGroupC4

example : (FusionModel.rankCounts 5).2 = (55,79) :=
  RankFive.braided_ribbon_counts

example :
    (FusionModel.rankCounts 2).2 + (FusionModel.rankCounts 3).2 +
      (FusionModel.rankCounts 4).2 + (FusionModel.rankCounts 5).2 = (140,220) := by
  rw [RankTwo.counts,RankThree.counts,RankFour.braided_ribbon_counts,RankFive.braided_ribbon_counts]
  rfl

#print axioms CatLib.RankFive.braided_ribbon_counts
