/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:54:28 +08:00
-/
module

public import CatLib.Classification.Modular.PrimeCounts
public import CatLib.Classification.Modular.Pointed.Catalog

/-!
# Prime modular realizations of the twelve low-rank rules

Among the rules in the prime catalog, only the Klein rule can support a
nontrivial decomposition. Restricting it to prime models leaves two
braided classes and five ribbon classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionTable PrimeModularRule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {a : PrimeModularRule}

/-- Outside the Klein entry, primality follows from modularity and the rule. -/
theorem prime_of_ne_klein (h : a ≠ .kleinFour)
    (P : RibbonRealization.Modular.{1,0} a.entry.laws) :
    letI := BraidedFusionCategory.ofExisting ℂ P.val.C
    P.val.ribbon.IsPrimeModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  let := SimpleClass.fintype ℂ P.val.C
  have rank : Nat.card (SimpleClass P.val.C) = a.entry.rank :=
    (Nat.card_congr P.val.labels.symm).trans (Nat.card_fin _)
  by_cases four : a.entry.rank = 4
  · by_contra bad
    obtain ⟨i,hi,w⟩ := nonprime_cover P.property (rank.trans four) bad
    have t := (categorification_iff_relabels ℂ a.entry.laws).mp ⟨P.val.identification⟩
    have cases' : a = .cyclicFour ∨ a = .adjointSeven :=
      (show ∀ x : PrimeModularRule, x ≠ .kleinFour → x.entry.rank = 4 →
        x = .cyclicFour ∨ x = .adjointSeven by decide +kernel) a h four
    have badIndex : i = 0 ∨ i = 2 := by
      rcases cases' with rfl|rfl
      · exact Or.inl (separated (n := 4) (by decide) (by decide) i (0 : Fin 5) (w.symm.trans t))
      · exact Or.inr (separated (n := 4) (by decide) (by decide) i (2 : Fin 5) (w.symm.trans t))
    omega
  · apply RibbonStructure.isPrimeModular_of_prime_rank P.property
    rw [rank]
    cases a <;> first | decide | exact (four rfl).elim

def primeModels (h : a ≠ .kleinFour) :
    Model a ≃ RibbonRealization.Modular.{1,0} a.entry.laws where
  toFun P := ⟨P.toRibbonRealization,P.prime.1⟩
  invFun P := ⟨P.val,prime_of_ne_klein h P⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Counts restricted to prime modular categories, in the two equivalence relations. -/
def primeCounts (a : PrimeModularRule) : ℕ × ℕ :=
  (Nat.card (Quotient (Model.braidedSetoid a)), Nat.card (Quotient (Model.ribbonSetoid a)))

theorem primeCounts_eq (a : PrimeModularRule) :
    primeCounts a = if a = .kleinFour then (2,5) else primeRuleCounts a := by
  split
  · subst a
    exact LowRankPointed.Shape.exact_catalog_counts.2.2.2.1
  · rename_i h
    rw [← entryCounts_prime]
    unfold primeCounts entryCounts
    exact Prod.ext
      (Nat.card_congr (Quotient.congr (primeModels h) (fun _ _ => Iff.rfl)))
      (Nat.card_congr (Quotient.congr (primeModels h) (fun _ _ => Iff.rfl)))

/-- Every rule in the prime catalog is realized by an actual prime modular category. -/
theorem prime_realized (a : PrimeModularRule) : Nonempty (Model a) := by
  have h : (primeCounts a).2 ≠ 0 := by rw [primeCounts_eq]; cases a <;> decide
  change Nat.card (Quotient (Model.ribbonSetoid a)) ≠ 0 at h
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  exact ⟨x.out⟩

end CatLib.LowRankModular
