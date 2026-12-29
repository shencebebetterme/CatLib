/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:45:27 +08:00
-/
module

public import CatLib.Classification.Modular.PrimeCounts
public import CatLib.Classification.Modular.FamilyCounts
public import CatLib.Classification.RankFour.FibonacciTimesC2
public import CatLib.Classification.RankFour.FibonacciSquareClasses

/-!
# Exact counts of complex modular categories of ranks two through five

Each pair counts equivalence classes of actual modular categories. The first
coordinate uses linear braided equivalence and the second uses linear ribbon
equivalence. Rank four includes the two nonpointed Deligne product rules.
The pointed products already occur among the pointed entries.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionTable PrimeModularRule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem fibonacciTimesC2_counts :
    entryCounts (.ofLaws RankFour.Model.fibonacciTimesC2.table_laws) = (8,16) :=
  entryCounts_of (a := .ofLaws RankFour.Model.fibonacciTimesC2.table_laws)
    RankFour.fibonacciTimesC2_ribbon RankFour.fibonacciTimesC2_nondegenerate_count
    RankFour.fibonacciTimesC2_modular_count

theorem fibonacciSquared_counts :
    entryCounts (.ofLaws RankFour.Model.fibonacciSquared.table_laws) = (10,10) :=
  entryCounts_of (a := .ofLaws RankFour.Model.fibonacciSquared.table_laws)
    Fibonacci.Square.ribbon_nonempty Fibonacci.Square.card_nondegenerate Fibonacci.Square.card_modular

theorem entryCounts_four (i : Fin 5) :
    entryCounts (rows 4 i) = ![(4,8),(5,15),(6,6),(8,16),(10,10)] i := by
  fin_cases i
  · exact entryCounts_prime .cyclicFour
  · exact entryCounts_prime .kleinFour
  · exact entryCounts_prime .adjointSeven
  · exact fibonacciTimesC2_counts
  · exact fibonacciSquared_counts

theorem counts_four : counts 4 = (33,55) := by
  rw [counts_eq_sum (by decide) (by decide)]
  change ∑ i : Fin 5, entryCounts (rows 4 i) = _
  simp_rw [entryCounts_four]
  decide +kernel

/-- Every row in these ranks is realized over the complex numbers. -/
theorem realized {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) (i : Fin (size n)) :
    Nonempty (RibbonRealization.Modular.{1,0} (rows n i).laws) := by
  interval_cases n
  · exact primeRule_realized (two i)
  · exact primeRule_realized (three i)
  · apply realizable_of_ne_zero
    rw [entryCounts_four]
    change Fin 5 at i
    fin_cases i <;> decide
  · exact primeRule_realized (five i)

theorem exact_counts :
    counts 2 = (6,8) ∧ counts 3 = (16,24) ∧ counts 4 = (33,55) ∧ counts 5 = (22,26) :=
  ⟨counts_two,counts_three,counts_four,counts_five⟩

end CatLib.LowRankModular
