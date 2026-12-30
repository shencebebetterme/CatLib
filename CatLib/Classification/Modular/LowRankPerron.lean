/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:09:34 +08:00
-/
module

public import CatLib.Classification.LowRankBraidedPerron

/-! # Positive nondegenerate braidings on all thirty-nine fusion tables

The fourteen rows admitting modular structures are embedded into the
full table list. On the other rows the nondegenerate quotient is empty.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankRules
open CategoryTheory FusionTable LowRankModular
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000

/-- Inclusion of the modular list into the complete catalogue. -/
def modularRow : (n : ℕ) → Fin (size n) → Row
  | 0 => Fin.elim0
  | 1 => Fin.elim0
  | 2 => .two
  | 3 => fun i => .three (![.pointed,.ising,.evenSU2Five] i)
  | 4 => fun i => .four (four i)
  | 5 => fun i => .five (RankFive.modularModel i)
  | _+6 => Fin.elim0

variable {n : ℕ}

theorem modularRow_entry (lo : 2 ≤ n) (hi : n ≤ 5) (i : Fin (size n)) :
    entry (modularRow n i) = rows n i := by
  interval_cases n <;> fin_cases i <;> rfl

/-- Only the nondegenerate part of each pseudo-unitary fiber. -/
def modularPerronCounts : Row → ℕ
  | .two _ => 2
  | .three .ising => 8
  | .three .pointed | .three .evenSU2Five => 2
  | .four .cyclicFour | .four .fibonacciTimesC2 => 4
  | .four .kleinFour => 5
  | .four .fibonacciSquared => 3
  | .four .adjointSU2Level7 => 2
  | .five .vecC5 | .five .adjointSU2Level9 | .five .adjointSU3Level4 => 2
  | .five .su2Level4 => 4
  | _ => 0

theorem modularPerronCounts_pos :
    ∀ a, 0 < modularPerronCounts a ↔ ∃ i, a = modularRow (rank a) i := by
  decide +kernel

private theorem two_count (i : Fin 2) :
    BraidedRealization.nondegeneratePseudoCount (rows 2 i).laws = modularPerronCounts (.two i) := by
  rw [Entry.pseudoUnitaryNondegenerate_eq _ (RankTwo.tensorCount_pos i)
    (RankTwo.galois i) ((LowRankModular.rank (by decide : 2 ≤ 2) (by decide) i).trans_le (by decide)),
    RankTwo.dimensionRatio]
  have c : entryCounts (rows 2 i) = primeRuleCounts (two i) := entryCounts_prime _
  rw [c]
  fin_cases i <;> rfl

private theorem three_count (i : Fin 3) :
    BraidedRealization.nondegeneratePseudoCount (rows 3 i).laws =
      modularPerronCounts (modularRow 3 i) := by
  let m : RankThree.Model := ![.pointed,.ising,.evenSU2Five] i
  have eq : RankThree.entry m = rows 3 i :=
    modularRow_entry (by decide : 2 ≤ 3) (by decide) i
  have c : entryCounts (RankThree.entry m) = primeRuleCounts (three i) := by
    rw [eq]
    exact entryCounts_prime _
  rw [← eq,Entry.pseudoUnitaryNondegenerate_eq _ (RankThree.tensorCount_pos m)
    (RankThree.pseudoUnitary_conjugate (m := m)) (by change 3 ≤ 5; decide),
    RankThree.dimensionRatio,c]
  dsimp only [m]
  fin_cases i <;> rfl

private theorem four_count (i : Fin 5) :
    BraidedRealization.nondegeneratePseudoCount (rows 4 i).laws =
      modularPerronCounts (modularRow 4 i) := by
  by_cases h : i = 4
  · subst i
    exact (BraidedRealization.nondegeneratePseudoCount_eq Fibonacci.Square.nondegenerate).trans
      Fibonacci.Square.pseudoUnitary_braided_count
  have ne : four i ≠ .fibonacciSquared := by
    fin_cases i <;> first | decide | exact (h rfl).elim
  let a := RankFour.entry (four i)
  have c : entryCounts a = ![(4,8),(5,15),(6,6),(8,16),(10,10)] i := entryCounts_four i
  change BraidedRealization.nondegeneratePseudoCount a.laws = _
  rw [Entry.pseudoUnitaryNondegenerate_eq _ (a.tensorCount_pos (four i).realization)
    (RankFour.Model.pseudoUnitary_conjugate ne) (by change 4 ≤ 5; decide),c]
  rw [show a.dimensionRatio = _ from RankFour.dimensionRatio _ ne]
  fin_cases i <;> first | rfl | exact (h rfl).elim

private theorem five_count (i : Fin 4) :
    BraidedRealization.nondegeneratePseudoCount (rows 5 i).laws =
      modularPerronCounts (modularRow 5 i) := by
  let m := RankFive.modularModel i
  have eq : RankFive.entry m = rows 5 i :=
    modularRow_entry (by decide : 2 ≤ 5) le_rfl i
  have c : entryCounts (RankFive.entry m) = primeRuleCounts (five i) := by
    rw [eq]
    exact entryCounts_prime _
  rw [← eq,Entry.pseudoUnitaryNondegenerate_eq _
    ((RankFive.entry m).tensorCount_pos (RankFive.realization m))
    (RankFive.pseudoUnitary_conjugate (m := m)) le_rfl,RankFive.dimensionRatio,c]
  dsimp only [m]
  fin_cases i <;> rfl

theorem modularRowCount (lo : 2 ≤ n) (hi : n ≤ 5) (i : Fin (size n)) :
    BraidedRealization.nondegeneratePseudoCount (rows n i).laws =
      modularPerronCounts (modularRow n i) := by
  interval_cases n
  · exact two_count i
  · exact three_count i
  · exact four_count i
  · exact five_count i

theorem modularPerronCount (a : Row) :
    BraidedRealization.nondegeneratePseudoCount (entry a).laws = modularPerronCounts a := by
  have b := bounds a
  rw [entry_rank] at b
  by_cases h : ∃ i, a = modularRow (rank a) i
  · obtain ⟨i,e⟩ := h
    exact (show entry a = rows (rank a) i from
      (congrArg entry e).trans (modularRow_entry b.1 b.2 i)) ▸
      (modularRowCount b.1 b.2 i).trans (congrArg modularPerronCounts e.symm)
  let : IsEmpty (BraidedRealization.Nondegenerate.{1,0} (entry a).laws) := by
    constructor
    intro P
    obtain ⟨i,t,_⟩ := nondegenerate_unique b.1 b.2 P.property
      (P.val.rank.trans (entry_rank a))
    refine h ⟨i,separated _ _ (P.val.relabels.symm.trans ?_)⟩
    rwa [modularRow_entry b.1 b.2]
  have z := Nat.eq_zero_of_not_pos (mt (modularPerronCounts_pos a).mp h)
  rw [z,BraidedRealization.nondegeneratePseudoCount,Nat.card_of_isEmpty]

theorem modular_row_count : Fintype.card {a // 0 < modularPerronCounts a} = 14 := by
  decide +kernel

end CatLib.LowRankRules
