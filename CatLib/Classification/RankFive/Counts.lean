/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:23:01 +08:00
-/
module

public import CatLib.Classification.BraidableCounts
public import CatLib.Classification.SmallRankCounts
public import CatLib.Classification.RankFive.RuleCounts
public import CatLib.Classification.RankFive.AdjointEightClasses
public import CatLib.Classification.RankFive.RepD14.Classes
public import CatLib.Classification.RankFive.RepS4.Classes
public import CatLib.Classification.RankFive.RepA5.Classes
public import CatLib.Classification.RankFive.RepAffine20.Classes
public import CatLib.Classification.RankFive.RepFrobenius21.Classes
public import CatLib.Models.TambaraYamagami.Klein.Classification

/-! # Braided and ribbon equivalence classes of rank five

The underlying fusion rules split both counts. The cyclic group ring
appears in both the degenerate and nondegenerate lists of fusion rules
and contributes just one row to the full list.
-/

@[expose] public section
universe u v

noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

theorem braided_counts_eq_sum :
    (FusionModel.rankCounts.{u,v} 5).2 = ∑ m, (entry m).counts.2 := by
  apply Entry.braided_counts_eq_sum entry entries_separated
  intro P b
  refine ⟨fun rank => ?_,Entry.rank_of_supported entry (fun _ => rfl)⟩
  obtain ⟨m,⟨_,h⟩,_⟩ := braided_classification (C := P.carrier) rank
  let := SimpleClass.fintype ℂ P.carrier
  exact ⟨m,(categorification_iff_relabels ℂ (table_laws m)).mpr h⟩

def braidedCounts : Model → ℕ × ℕ
  | .vecC5 => (3,3)
  | .tyKlein => (20,40)
  | .su2Level4 => (4,8)
  | .repD14 => (3,3)
  | .repS4 => (2,2)
  | .adjointSU2Level8 => (4,4)
  | .adjointSU2Level9 => (10,10)
  | .repA5 => (1,1)
  | .repAffine20 => (1,1)
  | .repFrobenius21 => (1,1)
  | .adjointSU3Level4 => (6,6)
  | _ => (0,0)

private theorem excluded {m : Model} (h : m ∉ braidedModels) : (entry m).counts.2 = (0,0) := by
  let : IsEmpty (BraidedRealization.{1,0} ℂ (table_laws m)) :=
    ⟨fun P => h ((mem_braidedModels_iff m).mpr ⟨P⟩)⟩
  let : IsEmpty (RibbonRealization.{1,0} ℂ (table_laws m)) :=
    ⟨fun P => isEmptyElim P.toBraidedRealization⟩
  exact Prod.ext Nat.card_of_isEmpty Nat.card_of_isEmpty

theorem braidedCounts_of_rule (m : Model) :
    (entry m).counts.2 = braidedCounts m := by
  cases m
  case vecC5 => exact congrArg Prod.snd (LowRankModular.counts_of_prime_rule .cyclicFive)
  case tyKlein =>
    obtain ⟨_,a,b⟩ := TambaraYamagami.Klein.card_classes
    exact Prod.ext a b
  case su2Level4 => exact congrArg Prod.snd (LowRankModular.counts_of_prime_rule .suTwoFour)
  case adjointSU2Level8 => exact Prod.ext AdjointEight.card_braided AdjointEight.card_ribbon
  case adjointSU2Level9 => exact congrArg Prod.snd (LowRankModular.counts_of_prime_rule .adjointNine)
  case adjointSU3Level4 => exact congrArg Prod.snd (LowRankModular.counts_of_prime_rule .adjointThreeFour)
  case repD14 => exact Prod.ext RepD14.card_braided RepD14.card_ribbon
  case repA5 => exact Prod.ext RepA5.card_braided RepA5.card_ribbon
  case repAffine20 => exact Prod.ext RepAffine20.card_braided RepAffine20.card_ribbon
  case repFrobenius21 => exact Prod.ext RepFrobenius21.card_braided RepFrobenius21.card_ribbon
  case repS4 => exact Prod.ext RepS4.card_braided RepS4.card_ribbon
  all_goals exact excluded (by decide +kernel)

/-- Full rank-five counts, with no nondegeneracy condition. -/
theorem braided_ribbon_counts : (FusionModel.rankCounts.{u,v} 5).2 = (55,79) := by
  rw [braided_counts_eq_sum]
  simp_rw [braidedCounts_of_rule]
  decide +kernel

end CatLib.RankFive
