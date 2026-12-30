/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:07:48 +08:00
-/
module

public import CatLib.Classification.SmallRankBraidedPerron
public import CatLib.Classification.LowRankTensorCounts
public import CatLib.Classification.RankFour.FibonacciSquareUnitary

/-! # Pseudo-unitary braidings through rank five

All thirty-nine tables in ranks two through five occur in the count.
For the Fibonacci square we use the positive pair classification.
The mixed orbit on that row never meets the Perron fiber.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u v

theorem FusionTable.Entry.tensorCount_pos (a : Entry) (P : Realization.{1,0} ℂ a.laws) :
    0 < a.counts.1 :=
  Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ P⟩,a.finite_tensor⟩

namespace RankFour

theorem dimensionRatio (m : Model) (ne : m ≠ .fibonacciSquared) :
    (entry m).dimensionRatio = ModelDimension.principalDegree m :=
  ((entry m).dimensionRatio_eq ((entry m).tensorCount_pos m.realization)
    (Model.pseudoUnitary_conjugate ne)).trans (perron_degree m)

def braidedPerronCounts (m : Model) : ℕ :=
  if m = .fibonacciSquared then 3 else (braidedCounts m).1 / ModelDimension.principalDegree m

theorem braidedPerronCount (m : Model) :
    BraidedRealization.pseudoUnitaryCount (entry m).laws = braidedPerronCounts m := by
  by_cases ne : m = .fibonacciSquared
  · subst m
    exact Fibonacci.Square.pseudoUnitary_braided_count
  rw [Entry.pseudoUnitaryBraided_eq _ ((entry m).tensorCount_pos m.realization)
    (Model.pseudoUnitary_conjugate ne),dimensionRatio m ne,counts_of_rule,
    braidedPerronCounts,ite_eq_right ne]

theorem braided_perron_count : FusionModel.pseudoUnitaryBraidedRankCount.{u,v} 4 = 37 := by
  rw [FusionModel.pseudoUnitaryBraidedRankCount,
    Entry.pseudoUnitaryBraidedCount_eq_sum entry entries_separated rank_iff_supported]
  simp_rw [braidedPerronCount]
  rw [← tableOneIndex.sum_comp]
  decide +kernel

end RankFour

namespace RankFive

theorem dimensionRatio (m : Model) : (entry m).dimensionRatio = perronDegree m :=
  ((entry m).dimensionRatio_eq ((entry m).tensorCount_pos (realization m))
    (pseudoUnitary_conjugate (m := m))).trans (perron_degree m)

def braidedPerronCounts (m : Model) : ℕ := (braidedCounts m).1 / perronDegree m

theorem braidedPerronCount (m : Model) :
    BraidedRealization.pseudoUnitaryCount (entry m).laws = braidedPerronCounts m := by
  rw [Entry.pseudoUnitaryBraided_eq _ ((entry m).tensorCount_pos (realization m))
    (pseudoUnitary_conjugate (m := m)),dimensionRatio,counts_of_rule]
  rfl

theorem braided_perron_count : FusionModel.pseudoUnitaryBraidedRankCount.{u,v} 5 = 41 := by
  rw [FusionModel.pseudoUnitaryBraidedRankCount,
    Entry.pseudoUnitaryBraidedCount_eq_sum entry entries_separated rank_iff_supported]
  simp_rw [braidedPerronCount]
  rw [univ_models]
  decide +kernel

end RankFive

namespace LowRankRules

def braidedPerronCounts : Row → ℕ
  | .two i => ![4,2] i
  | .three m => RankThree.braidedPerronCounts m
  | .four m => RankFour.braidedPerronCounts m
  | .five m => RankFive.braidedPerronCounts m

theorem braidedPerronCount (a : Row) :
    BraidedRealization.pseudoUnitaryCount (entry a).laws = braidedPerronCounts a := by
  cases a with
  | two i => exact RankTwo.braidedPerronCount i
  | three m => exact RankThree.braidedPerronCount m
  | four m => exact RankFour.braidedPerronCount m
  | five m => exact RankFive.braidedPerronCount m

theorem braidedPerronCounts_pos :
    ∀ a, 0 < braidedPerronCounts a ↔ braidAllowed a := by
  decide +kernel

/-- Count braided equivalence classes, including degenerate braidings. -/
theorem braided_perron_count : FusionModel.pseudoUnitaryBraidedCount.{u,v} family = 100 := by
  rw [Entry.pseudoUnitaryBraidedCount_eq_sum entry separated rank_iff_supported]
  simp_rw [braidedPerronCount]
  decide +kernel

theorem braided_perron_count_through_five :
    FusionModel.pseudoUnitaryBraidedCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) =
      101 := by
  rw [Entry.pseudoUnitaryBraidedCount_eq_sum allEntries allEntries_separated through_five_supported,
    sum_allEntries (fun a => BraidedRealization.pseudoUnitaryCount a.laws),
    RankOne.braidedPerronCount,
    ← Entry.pseudoUnitaryBraidedCount_eq_sum entry separated rank_iff_supported.{u,v},
    braided_perron_count]

end LowRankRules
end CatLib
