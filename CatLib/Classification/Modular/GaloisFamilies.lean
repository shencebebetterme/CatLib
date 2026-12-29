/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:23:31 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.GaloisOrbits
public import CatLib.Classification.RankThree.Modular.GaloisIsing
public import CatLib.Classification.RankFour.Modular.FibonacciPointedOrbits
public import CatLib.Classification.RankFour.Modular.FibonacciSquareOrbits

/-! # Galois orbit sizes for every low-rank fusion rule

The multisets count actual classes in each orbit. Their first and
second components refer to linear braided and linear ribbon equivalence.
-/

@[expose] public section
namespace CatLib.LowRankModular
open FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-- Entries in the same order as the low-rank classification tables. -/
def rowOrbitSizes : (n : ℕ) → Fin (size n) → Multiset ℕ × Multiset ℕ
  | 0 => Fin.elim0
  | 1 => Fin.elim0
  | 2 => ![({2},{2,2}),({4},{4})]
  | 3 => ![({2},{2}),({8},{8,8}),({6},{6})]
  | 4 => ![({4},{4,4}),({1,1,2,1},{1,1,1,1,1,2,2,2,1,2,1}),({6},{6}),({8},{8,8}),
            ({4,2,4},{4,2,4})]
  | 5 => ![({2},{2}),({4},{4,4}),({10},{10}),({6},{6})]
  | _+6 => Fin.elim0

theorem row_orbits {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) (i : Fin (size n)) :
    EntryOrbits (rows n i) (rowOrbitSizes n i).1 (rowOrbitSizes n i).2 := by
  interval_cases n
  · change Fin 2 at i
    fin_cases i
    · exact LowRankPointed.Shape.orbits .cyclicTwo
    · exact fibonacci_orbits
  · change Fin 3 at i
    fin_cases i
    · exact LowRankPointed.Shape.orbits .cyclicThree
    · exact ising_orbits
    · exact adjointFive_orbits
  · change Fin 5 at i
    fin_cases i
    · exact LowRankPointed.Shape.orbits .cyclicFour
    · exact LowRankPointed.Shape.orbits .kleinFour
    · exact adjointSeven_orbits
    · exact fibonacciTimesC2_orbits
    · exact Fibonacci.Square.orbits
  · change Fin 4 at i
    fin_cases i
    · exact LowRankPointed.Shape.orbits .cyclicFive
    · exact suTwoFour_orbits
    · exact adjointNine_orbits
    · exact adjointThreeFour_orbits

/-- The ranks outside the range of this classification are left blank. -/
def orbitSizes : ℕ → Multiset ℕ × Multiset ℕ
  | 1 => ({1},{1})
  | 2 => ({2,4},{2,2,4})
  | 3 => ({2,6,8},{2,6,8,8})
  | 4 => ({1,1,1,2,2,4,4,4,6,8},{1,1,1,1,1,1,1,2,2,2,2,2,4,4,4,4,6,8,8})
  | 5 => ({2,4,6,10},{2,4,4,6,10})
  | _ => (0,0)

theorem orbitSizes_eq_sum {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    orbitSizes n = ∑ i, rowOrbitSizes n i := by
  interval_cases n <;> decide +kernel

theorem orbits_two_to_five {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    OrbitSizes (ModularRankModel.BraidedOrbit.{1} n) (orbitSizes n).1 ∧
      OrbitSizes (ModularRankModel.RibbonOrbit.{1} n) (orbitSizes n).2 := by
  rw [orbitSizes_eq_sum lo hi,Prod.fst_sum,Prod.snd_sum]
  exact ⟨braided_orbit_sizes lo hi _ (fun i => (row_orbits lo hi i).1),
    ribbon_orbit_sizes lo hi _ (fun i => (row_orbits lo hi i).2)⟩

end CatLib.LowRankModular
