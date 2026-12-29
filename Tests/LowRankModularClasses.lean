/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:50:59 +08:00
-/
module

import CatLib.Classification.Modular.LowRankCounts
import CatLib.Classification.Modular.PrimeRankCounts

/-! # Equivalence classes of low-rank modular categories -/

noncomputable section
open CatLib CategoryTheory CatLib.TensorCategory CatLib.FusionTable
open CatLib.LowRankModular
universe u

example : counts 2 = (6,8) ∧ counts 3 = (16,24) ∧ counts 4 = (33,55) ∧ counts 5 = (22,26) :=
  exact_counts

-- Rank four has product categories, including some with the Klein rule.
example : primeRankCounts 4 = (12,19) ∧ counts 4 = (33,55) :=
  ⟨primeRankCounts_four,counts_four⟩

example : primeCounts .kleinFour = (2,5) ∧
    entryCounts (PrimeModularRule.entry .kleinFour) = (5,15) :=
  ⟨primeCounts_eq .kleinFour,entryCounts_prime .kleinFour⟩

example (a : PrimeModularRule) : Nonempty (PrimeModularRule.Model a) :=
  prime_realized a

example : Nat.card (ModularRankModel.Classes.{u} 4) = 55 :=
  congrArg Prod.snd ((counts_universe 4).trans counts_four)

example : Nat.card (ModularRankModel.BraidedClasses.{u} 5) = 22 :=
  congrArg Prod.fst ((counts_universe 5).trans counts_five)

example {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) (i : Fin (size n)) :
    Nonempty (RibbonRealization.Modular.{1,0} (rows n i).laws) :=
  realized lo hi i

-- The small-rank braided count does not require a choice of twist.
example : Nat.card (BraidedRankModel.Nondegenerate.Classes.{1,0} 3) = 16 :=
  small_nondegenerate_counts.2

-- Equality in the same quotient compares categories in unrelated universes.
section
open CatLib.ModularRankModel

variable {n : ℕ} {C D : Type*}
    [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    {r : RibbonStructure C} {s : RibbonStructure D}
    (hr : r.IsModular ℂ) (hc : Nat.card (SimpleClass C) = n)
    (hs : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) = n)

example : ribbonClassOf hr hc = ribbonClassOf hs hd ↔ IsRibbonEquivalent ℂ r.θ s.θ :=
  ribbonClassOf_eq_iff hr hc hs hd

example : braidedClassOf hr hc = braidedClassOf hs hd ↔ IsBraidedEquivalent ℂ C D :=
  braidedClassOf_eq_iff hr hc hs hd

end

-- A family of actual rank-four models is exhaustive exactly at the
-- computed bound, even if some members of the family repeat.
example {I : Type*} {C : I → Type*}
    [∀ i, Category* (C i)] [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    {r : ∀ i, RibbonStructure (C i)}
    (m : ∀ i, (r i).IsModular ℂ) (rank : ∀ i, Nat.card (SimpleClass (C i)) = 4) :
    Nat.card (Quotient (RibbonStructure.familySetoid ℂ r)) = 55 ↔
      ∀ P : ModularRankModel.{1} 4, ∃ i, IsRibbonEquivalent ℂ (r i).θ P.twist.θ := by
  have e : Nat.card (ModularRankModel.Classes.{1} 4) = 55 := congrArg Prod.snd counts_four
  rw [← e]
  exact (ModularRankModel.ribbon_family_card m rank).2

#print axioms LowRankModular.exact_counts
#print axioms LowRankModular.exact_prime_counts
#print axioms LowRankModular.prime_realized
#print axioms LowRankModular.realized
#print axioms LowRankModular.small_nondegenerate_counts
#print axioms ModularRankModel.ribbon_family_card
#print axioms ModularRankModel.braided_family_card
