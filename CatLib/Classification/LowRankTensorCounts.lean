/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:21:25 +08:00
-/
module

public import CatLib.Classification.LowRankFiniteness
public import CatLib.Classification.RankOneCounts
public import CatLib.Classification.RankFour.TensorCounts
public import CatLib.Classification.RankFive.TensorCounts

/-! # Counts of low-rank fusion categories

The sums count classes of actual categories in arbitrary object and
morphism universes. They identify tensor, braided and ribbon structures
by the corresponding linear equivalences. The underlying simple objects have no chosen labels.
The rank-one family can be included separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankRules
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v
set_option synthInstance.maxSize 4096

/-- An explicit partition of the catalogue by rank. -/
def rowsByRank : (Fin 2 ⊕ RankThree.Model ⊕ RankFour.Model ⊕ RankFive.Model) ≃ Row where
  toFun := Sum.elim .two (Sum.elim .three (Sum.elim .four .five))
  invFun
    | .two i => .inl i
    | .three a => .inr (.inl a)
    | .four a => .inr (.inr (.inl a))
    | .five a => .inr (.inr (.inr a))
  left_inv := by rintro (i|a|b|c) <;> rfl
  right_inv := by intro a; cases a <;> rfl

/-- Any additive statistic of the tables can be evaluated rank by rank. -/
theorem sum_entries {M : Type*} [AddCommMonoid M] (f : Entry → M) :
    ∑ a, f (entry a) =
      ∑ i, f (LowRankModular.rows 2 i) + ∑ i, f (RankThree.entry i) +
      ∑ i, f (RankFour.entry i) + ∑ i, f (RankFive.entry i) := by
  rw [← rowsByRank.sum_comp]
  simp only [Fintype.sum_sum_type,add_assoc]
  rfl

/-- The three quotients all decompose by the unnumbered fusion rules. -/
theorem counts_by_rank : FusionModel.counts.{u,v} family =
    FusionModel.rankCounts.{u,v} 2 + FusionModel.rankCounts.{u,v} 3 +
    FusionModel.rankCounts.{u,v} 4 + FusionModel.rankCounts.{u,v} 5 := by
  rw [Entry.counts_eq_sum entry separated rank_iff_supported, sum_entries Entry.counts]
  have two : FusionModel.rankCounts.{u,v} 2 = ∑ i, (LowRankModular.rows 2 i).counts :=
    Entry.counts_eq_sum (LowRankModular.rows 2)
      (LowRankModular.separated (by decide) (by decide)) RankTwo.rank_iff_supported
  have three : FusionModel.rankCounts.{u,v} 3 = ∑ i, (RankThree.entry i).counts :=
    Entry.counts_eq_sum RankThree.entry RankThree.entries_separated RankThree.rank_iff_supported
  rw [two, three, RankFour.counts_eq_sum, RankFive.counts_eq_sum]

/-- Ranks two to five, including categories that admit no braiding. -/
theorem counts : FusionModel.counts.{u,v} family =
    (115 + 2 * RankFour.perronCount .evenPart2D2, 140, 220) := by
  rw [counts_by_rank, RankTwo.counts, RankThree.counts, RankFour.counts, RankFive.counts]
  refine Prod.ext ?_ rfl
  simp only [Prod.fst_add]
  ring

theorem tensor_count_lower : 117 ≤ (FusionModel.counts.{u,v} family).1 := by
  rw [counts_by_rank, RankTwo.counts, RankThree.counts, RankFive.counts]
  exact Nat.add_le_add_right (Nat.add_le_add_left RankFour.tensor_count_lower.{u,v} 19) 45

/-- Add the unit rule to the catalogue of ranks two through five. -/
def allEntries : Unit ⊕ Row → Entry := Sum.elim RankOne.entry entry

theorem allEntries_separated : Entry.Separated allEntries :=
  Entry.separated_sum RankOne.entry entry RankOne.entries_separated separated
    (fun _ j => ne_of_lt (show 1 < (entry j).rank from (bounds j).1))

theorem through_five_supported (P : FusionModel ℂ) :
    Nat.card (SimpleClass P.carrier) ≤ 5 ↔ Entry.Supported allEntries P := by
  rw [allEntries,Entry.supported_sum,← RankOne.rank_iff_supported,← rank_iff_supported]
  let := SimpleClass.fintype ℂ P.carrier
  have pos : 0 < Nat.card (SimpleClass P.carrier) :=
    Nat.card_pos_iff.mpr ⟨⟨fusionUnitClass ℂ⟩,inferInstance⟩
  unfold family
  omega

theorem sum_allEntries {M : Type*} [AddCommMonoid M] (f : Entry → M) :
    ∑ i, f (allEntries i) = f (RankOne.entry ()) + ∑ i, f (entry i) := by
  rw [Fintype.sum_sum_type]
  simp [allEntries]

/-- Including the tensor unit category adds one class of each kind. -/
theorem counts_through_five :
    FusionModel.counts.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) =
      (116 + 2 * RankFour.perronCount .evenPart2D2, 141, 221) := by
  rw [Entry.counts_eq_sum allEntries allEntries_separated through_five_supported,
    sum_allEntries Entry.counts, RankOne.entry_counts,
    ← Entry.counts_eq_sum entry separated (rank_iff_supported.{u,v}), counts]
  refine Prod.ext ?_ rfl
  simp only [Prod.fst_add,← add_assoc]

end CatLib.LowRankRules
