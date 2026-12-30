/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:52:23 +08:00
-/
module

public import CatLib.Classification.LowRankTensorCounts
public import CatLib.Classification.SmallRankPerronCounts

/-!
# Counts of pseudo-unitary tensor categories through rank five

The rank-by-rank formulas count tensor equivalence classes whose
intrinsic dimension is the global Frobenius–Perron dimension. They
make no choice of spherical structure on the objects being counted.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
universe u v

namespace RankFour

theorem perron_count : FusionModel.pseudoUnitaryRankCount.{u,v} 4 =
    31 + perronCount .evenPart2D2 := by
  rw [FusionModel.pseudoUnitaryRankCount,
    Entry.pseudoUnitaryCount_eq_sum entry entries_separated rank_iff_supported]
  change (∑ m, perronCount m) = _
  conv_lhs => simp only [perronCount_eq]
  rw [← tableOneIndex.sum_comp]
  norm_num [Fin.sum_univ_succ,tableOneIndex,tensorCounts,ModelDimension.principalDegree]
  ring

end RankFour

namespace RankFive

theorem perron_count : FusionModel.pseudoUnitaryRankCount.{u,v} 5 = 33 := by
  rw [FusionModel.pseudoUnitaryRankCount,
    Entry.pseudoUnitaryCount_eq_sum entry entries_separated rank_iff_supported]
  change (∑ m, perronCount m) = _
  conv_lhs => simp only [perronCount_eq]
  rw [univ_models]
  norm_num [tensorCounts,perronDegree]

end RankFive

namespace LowRankRules

/-- The pseudo-unitary part of the rank two through five census. -/
theorem perron_counts_by_rank : FusionModel.pseudoUnitaryCount.{u,v} family =
    FusionModel.pseudoUnitaryRankCount.{u,v} 2 + FusionModel.pseudoUnitaryRankCount.{u,v} 3 +
    FusionModel.pseudoUnitaryRankCount.{u,v} 4 + FusionModel.pseudoUnitaryRankCount.{u,v} 5 := by
  rw [Entry.pseudoUnitaryCount_eq_sum entry separated rank_iff_supported,
    sum_entries (fun a => Realization.pseudoUnitaryCount a.laws)]
  unfold FusionModel.pseudoUnitaryRankCount
  rw [Entry.pseudoUnitaryCount_eq_sum (LowRankModular.rows 2)
        (LowRankModular.separated (by decide) (by decide)) RankTwo.rank_iff_supported,
      Entry.pseudoUnitaryCount_eq_sum RankThree.entry RankThree.entries_separated
        RankThree.rank_iff_supported,
      Entry.pseudoUnitaryCount_eq_sum RankFour.entry RankFour.entries_separated
        RankFour.rank_iff_supported,
      Entry.pseudoUnitaryCount_eq_sum RankFive.entry RankFive.entries_separated
        RankFive.rank_iff_supported]

/-- Pseudo-unitary classes in the 39 rows, including the 2D2 fiber. -/
theorem perron_total : FusionModel.pseudoUnitaryCount.{u,v} family =
    78 + RankFour.perronCount .evenPart2D2 := by
  rw [perron_counts_by_rank,RankTwo.perron_count,RankThree.perron_count,
    RankFour.perron_count,RankFive.perron_count]
  ring

/-- Accounting for each Galois orbit compares the pseudo-unitary and
unrestricted counts independently of the size of the 2D2 fiber. -/
theorem perron_count :
    2 * FusionModel.pseudoUnitaryCount.{u,v} family =
      41 + (FusionModel.counts.{u,v} family).1 := by
  rw [perron_total,counts]
  ring

theorem perron_count_lower : 79 ≤ FusionModel.pseudoUnitaryCount.{u,v} family := by
  have t := tensor_count_lower.{u,v}
  have e := perron_count.{u,v}
  omega

theorem perron_count_through_five :
    FusionModel.pseudoUnitaryCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) =
      1 + FusionModel.pseudoUnitaryCount.{u,v} family := by
  rw [Entry.pseudoUnitaryCount_eq_sum allEntries allEntries_separated through_five_supported,
    sum_allEntries (fun a => Realization.pseudoUnitaryCount a.laws),RankOne.perronCount_unit,
    Entry.pseudoUnitaryCount_eq_sum entry separated rank_iff_supported]

end LowRankRules
end CatLib
