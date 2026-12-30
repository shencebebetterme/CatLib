/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:11:35 +08:00
-/
module

public import CatLib.Classification.SmallRankCounts
public import CatLib.Classification.RankFour.Braiding
public import CatLib.Classification.RankFour.AdjointSixClasses
public import CatLib.Classification.RankFour.RepD10.Classes
public import CatLib.Classification.RankFour.RepA4.Classes

/-! # All braided and ribbon classes of rank four

Five rings have modular realizations, and their counts already include
degenerate braidings. The adjoint level-six ring and the representation
rings of D₁₀ and A₄ contribute another seven classes. No braiding exists
on the other seven rings.
-/

@[expose] public section
universe u v

noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def entry (m : Model) : Entry := .ofLaws m.table_laws

theorem entries_separated : Entry.Separated entry :=
  fun _ _ h => Model.eq_of_table_isomorphic h

theorem rank_iff_supported (P : FusionModel ℂ) :
    Nat.card (SimpleClass P.carrier) = 4 ↔ Entry.Supported entry P := by
  refine ⟨fun h => ?_, Entry.rank_of_supported entry (n := 4) (P := P) (fun _ => rfl)⟩
  exact (classification_of_rank_four (C := P.carrier) h).exists

theorem counts_eq_sum : FusionModel.rankCounts.{u,v} 4 = ∑ m, (entry m).counts :=
  Entry.counts_eq_sum entry entries_separated rank_iff_supported

/-- The two counts forget the chosen numbering, retaining respectively
the braiding and the full ribbon structure. -/
def braidedCounts : Model → ℕ × ℕ
  | .kleinFour => (10,30)
  | .fibonacciTimesC2 => (16,32)
  | .repD10 => (3,3)
  | .adjointSU2Level6 => (2,2)
  | .fibonacciSquared => (10,10)
  | .adjointSU2Level7 => (6,6)
  | .cyclicFour => (8,16)
  | .repA4 => (2,2)
  | _ => (0,0)

private theorem excluded {m : Model} (h : m.braidAllowed = false) :
    (entry m).counts.2 = (0,0) := by
  let := Model.no_braided_realization.{1,0} m h
  let := Model.no_ribbon_realization.{1,0} m h
  exact Prod.ext Nat.card_of_isEmpty Nat.card_of_isEmpty

theorem braidedCounts_of_rule (m : Model) : (entry m).counts.2 = braidedCounts m := by
  cases m
  case kleinFour => exact congrArg Prod.snd (LowRankModular.counts_of_four_rule 1)
  case fibonacciTimesC2 => exact congrArg Prod.snd (LowRankModular.counts_of_four_rule 3)
  case repD10 => exact Prod.ext RepD10.card_braided RepD10.card_ribbon
  case adjointSU2Level6 => exact Prod.ext AdjointSix.braided_count AdjointSix.ribbon_count
  case fibonacciSquared => exact congrArg Prod.snd (LowRankModular.counts_of_four_rule 4)
  case adjointSU2Level7 => exact congrArg Prod.snd (LowRankModular.counts_of_four_rule 2)
  case cyclicFour => exact congrArg Prod.snd (LowRankModular.counts_of_four_rule 0)
  case repA4 => exact Prod.ext RepA4.card_braided RepA4.card_ribbon
  all_goals exact excluded rfl

theorem braided_ribbon_counts : (FusionModel.rankCounts.{u,v} 4).2 = (57,101) := by
  rw [counts_eq_sum,Prod.snd_sum]
  simp_rw [braidedCounts_of_rule]
  decide +kernel

end CatLib.RankFour
