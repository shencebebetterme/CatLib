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
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v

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


theorem FusionTable.Entry.hasBraiding_iff (a : Entry) :
    Nonempty (BraidedRealization.{1,0} ℂ a.laws) ↔ 0 < a.counts.2.1 := by
  constructor
  · rintro ⟨P⟩
    exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ P⟩,a.finite_braided⟩
  · intro h
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp h).1
    exact ⟨x.out⟩

namespace RankThree
theorem braided_realization_iff (m : Model) :
    Nonempty (BraidedRealization.{1,0} ℂ (table_laws m)) ↔ m ≠ .evenE6 := by
  rw [show Nonempty (BraidedRealization.{1,0} ℂ (table_laws m)) ↔ _ from
    (entry m).hasBraiding_iff,counts_of_rule]
  cases m <;> decide
end RankThree

/-- A tensor classification supplies the covering condition for all braidings. -/
theorem FusionTable.Entry.braidedCover {n : ℕ} {ι : Type*} {E : ι → Entry}
    (h : ∀ P : FusionModel.{1,0,0} ℂ, Nat.card (SimpleClass P.carrier) = n ↔
      Entry.Supported E P) (P : BraidedRankModel.{1,0} n) :
    ∃ i, Relabels (categoryRule ℂ P.carrier) (E i).table :=
  (Entry.supported_iff_relabels E ⟨P.carrier⟩).mp ((h _).mp P.rank)

def RankTwo.braidedRules :
    Quotient (BraidedRankModel.ruleSetoid.{u,v} 2) ≃ Fin 2 := by
  refine (Entry.braidedRuleClasses (rows 2) (separated (by decide) (by decide))
    (rank (by decide) (by decide)) (Entry.braidedCover RankTwo.rank_iff_supported)
    (ok := fun _ => True) ?_).trans (Equiv.subtypeUnivEquiv fun _ => trivial)
  intro i
  exact iff_true_intro ⟨(realized (by decide) (by decide) i).some.val.toBraidedRealization⟩

def RankThree.braidedRules :
    Quotient (BraidedRankModel.ruleSetoid.{u,v} 3) ≃ {m : RankThree.Model // m ≠ .evenE6} :=
  Entry.braidedRuleClasses RankThree.entry RankThree.entries_separated (fun _ => rfl)
    (Entry.braidedCover RankThree.rank_iff_supported) RankThree.braided_realization_iff

def RankFour.braidedRules :
    Quotient (BraidedRankModel.ruleSetoid.{u,v} 4) ≃ {m : RankFour.Model // m.braidAllowed} :=
  Entry.braidedRuleClasses RankFour.entry RankFour.entries_separated (fun _ => rfl)
    (Entry.braidedCover RankFour.rank_iff_supported) RankFour.Model.braided_realization_iff

theorem BraidedRankModel.small_rule_counts :
    Nat.card (Quotient (ruleSetoid.{u,v} 2)) = 2 ∧
    Nat.card (Quotient (ruleSetoid.{u,v} 3)) = 4 ∧
    Nat.card (Quotient (ruleSetoid.{u,v} 4)) = 8 := by
  rw [Nat.card_congr RankTwo.braidedRules,Nat.card_fin,Nat.card_congr RankThree.braidedRules,
    Nat.card_congr RankFour.braidedRules,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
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
