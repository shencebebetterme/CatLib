/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:16:23 +08:00
-/
module

public import CatLib.Classification.RealizedRules
public import CatLib.Classification.RankFour.Realizations
public import CatLib.Models.RankThree.Realizations

/-! # Fusion-rule classes in small ranks

At rank two, three or four, quotient all complex fusion categories by
isomorphism of fusion rules. For the second count we impose existence
of a modular realization of the same rules, without requiring the given
tensor category to admit a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable LowRankModular
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev FusionModel.RuleClasses (n : ℕ) :=
  Quotient (ruleRelation (fun P : FusionModel.{1,0,0} ℂ => Nat.card (SimpleClass P.carrier) = n))

def RankTwo.ruleClasses : FusionModel.RuleClasses 2 ≃ Fin 2 :=
  Entry.ruleClasses (rows 2) (separated (by decide) (by decide)) RankTwo.rank_iff_supported
    fun i => (realized (by decide) (by decide) i).some.val.toRealization

def RankThree.ruleClasses : FusionModel.RuleClasses 3 ≃ RankThree.Model :=
  Entry.ruleClasses RankThree.entry RankThree.entries_separated RankThree.rank_iff_supported
    RankThree.realization

def RankFour.ruleClasses : FusionModel.RuleClasses 4 ≃ RankFour.Model :=
  Entry.ruleClasses RankFour.entry RankFour.entries_separated RankFour.rank_iff_supported
    RankFour.Model.realization

theorem FusionModel.small_rule_counts :
    Nat.card (RuleClasses 2) = 2 ∧ Nat.card (RuleClasses 3) = 5 ∧
    Nat.card (RuleClasses 4) = 15 := by
  rw [Nat.card_congr RankTwo.ruleClasses,Nat.card_fin,Nat.card_congr RankThree.ruleClasses,
    Nat.card_congr RankFour.ruleClasses,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide +kernel

namespace LowRankModular

def ruleClasses {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    Quotient (FusionModel.ruleRelation (fun P : FusionModel.{1,0,0} ℂ => HasModularRule n P)) ≃ Fin (size n) :=
  Entry.ruleClasses (rows n) (separated lo hi) (supported_iff lo hi)
    fun i => (realized lo hi i).some.val.toRealization

theorem rule_count {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    Nat.card (Quotient (FusionModel.ruleRelation (fun P : FusionModel.{1,0,0} ℂ => HasModularRule n P))) = size n :=
  (Nat.card_congr (ruleClasses lo hi)).trans (Nat.card_fin _)

end LowRankModular
end CatLib
