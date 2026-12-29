/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:35:15 +08:00
-/
module

public import CatLib.Classification.Modular.LowRankClasses
public import CatLib.Classification.Modular.SmallRankBraided
public import CatLib.Classification.Pointed.ModularRealizations
public import CatLib.Classification.RankTwo.FibonacciModularClasses
public import CatLib.Models.Ising.PrimeModels
public import CatLib.Classification.Modular.AdjointSU2
public import CatLib.Classification.RankFive.LevelFourFibers
public import CatLib.Classification.RankFive.Modular.AdjointClasses

/-!
# Realization counts for the prime modular rules of ranks two through five

The first coordinate forgets the ribbon while retaining the braiding.
The second coordinate distinguishes inequivalent ribbons. Both quotients
allow arbitrary permutations of the simple objects. The rule belongs to
the prime catalog, but we count all modular realizations of that rule.
The Klein rule has both prime and nonprime realizations.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionTable PrimeModularRule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- All modular realizations of each rule in the prime catalog. -/
def primeRuleCounts : PrimeModularRule → ℕ × ℕ
  | .fibonacci => (4,4)
  | .cyclicTwo => (2,4)
  | .cyclicThree => (2,2)
  | .ising => (8,16)
  | .adjointFive => (6,6)
  | .cyclicFour => (4,8)
  | .kleinFour => (5,15)
  | .adjointSeven => (6,6)
  | .cyclicFive => (2,2)
  | .suTwoFour => (4,8)
  | .adjointNine => (10,10)
  | .adjointThreeFour => (6,6)

theorem pointed_entryCounts (s : LowRankPointed.Shape) :
    entryCounts s.rule.entry = s.modularCounts :=
  entryCounts_of (a := s.rule.entry) s.nondegenerate_ribbon rfl rfl

theorem entryCounts_prime (a : PrimeModularRule) : entryCounts a.entry = primeRuleCounts a := by
  obtain ⟨c₂,c₃,c₄,k₄,c₅⟩ := LowRankPointed.Shape.exact_modular_counts
  cases a
  · exact entryCounts_of (a := entry .fibonacci)
      Fibonacci.ribbon_nonempty Fibonacci.card_nondegenerate Fibonacci.card_modular
  · exact (pointed_entryCounts .cyclicTwo).trans c₂
  · exact (pointed_entryCounts .cyclicThree).trans c₃
  · exact entryCounts_of (a := entry .ising)
      Ising.nondegenerate_ribbon Ising.card_nondegenerate Ising.card_modular
  · exact entryCounts_of (a := entry .adjointFive)
      (fun P => adjoint_ribbon adjointFive_even (by decide) (by decide) P.val)
      adjointFive_counts.1 adjointFive_counts.2
  · exact (pointed_entryCounts .cyclicFour).trans c₄
  · exact (pointed_entryCounts .kleinFour).trans k₄
  · exact entryCounts_of (a := entry .adjointSeven)
      (fun P => adjoint_ribbon adjointSeven_even (by decide) (by decide) P.val)
      adjointSeven_counts.1 adjointSeven_counts.2
  · exact (pointed_entryCounts .cyclicFive).trans c₅
  · exact entryCounts_of (a := entry .suTwoFour) SlTwo.LevelFour.nondegenerate_ribbon
      SlTwo.LevelFour.card_nondegenerate SlTwo.LevelFour.card_modular
  · exact entryCounts_of (a := entry .adjointNine)
      (fun P => adjoint_ribbon adjointNine_even (by decide) (by decide) P.val)
      adjointNine_counts.1 adjointNine_counts.2
  · exact entryCounts_of (a := entry .adjointThreeFour) AdjointThreeFour.exists_ribbon
      AdjointThreeFour.card_nondegenerate AdjointThreeFour.card_modular

/-- Each catalog entry has an actual modular realization. -/
theorem primeRule_realized (a : PrimeModularRule) :
    Nonempty (RibbonRealization.Modular.{1,0} a.entry.laws) := by
  apply realizable_of_ne_zero
  rw [entryCounts_prime]
  cases a <;> decide

theorem counts_two : counts 2 = (6,8) := by
  rw [counts_eq_sum (by decide) (by decide)]
  change ∑ i : Fin 2, entryCounts (two i).entry = _
  simp_rw [entryCounts_prime]
  decide +kernel

theorem counts_three : counts 3 = (16,24) := by
  rw [counts_eq_sum (by decide) (by decide)]
  change ∑ i : Fin 3, entryCounts (three i).entry = _
  simp_rw [entryCounts_prime]
  decide +kernel

theorem counts_five : counts 5 = (22,26) := by
  rw [counts_eq_sum (by decide) (by decide)]
  change ∑ i : Fin 4, entryCounts (five i).entry = _
  simp_rw [entryCounts_prime]
  decide +kernel

/-- In these ranks a ribbon exists without assuming it as data, so the
braided counts also classify all nondegenerate braided fusion categories. -/
theorem small_nondegenerate_counts :
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{1,0} 2) = 6 ∧
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{1,0} 3) = 16 :=
  ⟨(Nat.card_congr (ModularRankModel.nondegenerateEquiv (by decide) (by decide)).symm).trans
    (congrArg Prod.fst counts_two),
   (Nat.card_congr (ModularRankModel.nondegenerateEquiv (by decide) (by decide)).symm).trans
    (congrArg Prod.fst counts_three)⟩

end CatLib.LowRankModular
