/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:59:39 +08:00
-/
module

public import CatLib.Classification.Modular.DimensionRatio
public import CatLib.Classification.LowRankGalois

/-! # Pseudo-unitary braidings through rank three -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable LowRankModular
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u v

def FusionModel.pseudoUnitaryBraidedRankCount (n : ℕ) : ℕ :=
  FusionModel.pseudoUnitaryBraidedCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) = n)

private theorem orbit (a : Entry) (r : a.rank ≤ 3) (P : Realization ℂ a.laws) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (P.conjugate σ.toRingEquiv).C :=
  HasPseudoUnitaryConjugate.of_rank_le_three (C := P.C)
    ((Nat.card_congr P.labels.symm).trans_le ((Nat.card_fin _).trans_le r))

namespace RankOne

theorem braidedPerronCount : BraidedRealization.pseudoUnitaryCount (entry ()).laws = 1 := by
  rw [Entry.pseudoUnitaryBraided_eq _ (by rw [entry_counts]; decide) (orbit _ (by decide)),
    Entry.dimensionRatio,entry_counts,perronCount_unit]
  rfl

theorem nondegeneratePerronCount :
    BraidedRealization.nondegeneratePseudoCount (entry ()).laws = 1 := by
  refine (BraidedRealization.nondegeneratePseudoCount_eq fun P => ?_).trans braidedPerronCount
  let := BraidedFusionCategory.ofExisting ℂ P.C
  apply (isMugerNondegenerate_iff ℂ (C := P.C)).mpr
  let : Subsingleton (Fin (entry ()).rank) := inferInstanceAs (Subsingleton (Fin 1))
  exact fun i _ => P.labels.symm.injective (Subsingleton.elim _ _)

theorem braided_perron_count : FusionModel.pseudoUnitaryBraidedRankCount.{u,v} 1 = 1 := by
  rw [FusionModel.pseudoUnitaryBraidedRankCount,
    Entry.pseudoUnitaryBraidedCount_eq_sum entry entries_separated rank_iff_supported]
  simpa using braidedPerronCount

end RankOne

namespace RankTwo

theorem dimensionRatio (i : Fin 2) :
    (rows 2 i).dimensionRatio = ![1,2] i := by
  fin_cases i
  · change PrimeModularRule.cyclicTwo.entry.dimensionRatio = 1
    have h : Realization.pseudoUnitaryCount PrimeModularRule.cyclicTwo.entry.laws = 2 :=
      perronCount_cyclic
    rw [Entry.dimensionRatio,counts_of_prime_rule,h]
    rfl
  · change PrimeModularRule.fibonacci.entry.dimensionRatio = 2
    have h : Realization.pseudoUnitaryCount PrimeModularRule.fibonacci.entry.laws = 1 :=
      perronCount_fibonacci
    rw [Entry.dimensionRatio,counts_of_prime_rule,h]
    rfl

theorem galois (i : Fin 2) (P : Realization ℂ (rows 2 i).laws) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (P.conjugate σ.toRingEquiv).C :=
  orbit _ ((LowRankModular.rank (by decide : 2 ≤ 2) (by decide) i).trans_le (by decide)) P

theorem tensorCount_pos (i : Fin 2) : 0 < (rows 2 i).counts.1 := by
  change 0 < (two i).entry.counts.1
  rw [counts_of_prime_rule]
  fin_cases i <;> decide

theorem braidedPerronCount (i : Fin 2) :
    BraidedRealization.pseudoUnitaryCount (rows 2 i).laws = ![4,2] i := by
  rw [Entry.pseudoUnitaryBraided_eq _ (tensorCount_pos i) (galois i),dimensionRatio]
  have c : (rows 2 i).counts = realizationCounts (two i) := counts_of_prime_rule _
  rw [c]
  fin_cases i <;> rfl

theorem braided_perron_count : FusionModel.pseudoUnitaryBraidedRankCount.{u,v} 2 = 6 := by
  rw [FusionModel.pseudoUnitaryBraidedRankCount,Entry.pseudoUnitaryBraidedCount_eq_sum (rows 2)
    (separated (by decide) (by decide)) rank_iff_supported]
  change (∑ i : Fin 2, BraidedRealization.pseudoUnitaryCount (rows 2 i).laws) = _
  rw [Fin.sum_univ_two,braidedPerronCount,braidedPerronCount]
  rfl

end RankTwo

namespace RankThree

theorem dimensionRatio (m : Model) :
    (entry m).dimensionRatio = (realizationCounts m).1 / perronCounts m := by
  have q : Realization.pseudoUnitaryCount (entry m).laws = perronCounts m := perronCount_eq m
  rw [Entry.dimensionRatio,counts_of_rule,q]

theorem tensorCount_pos (m : Model) : 0 < (entry m).counts.1 := by
  rw [counts_of_rule]
  cases m <;> decide

def braidedPerronCounts : Model → ℕ
  | .pointed => 3
  | .ising => 8
  | .repS3 => 3
  | .evenE6 => 0
  | .evenSU2Five => 2

theorem braidedPerronCount (m : Model) :
    BraidedRealization.pseudoUnitaryCount (entry m).laws = braidedPerronCounts m := by
  rw [Entry.pseudoUnitaryBraided_eq _ (tensorCount_pos m) (pseudoUnitary_conjugate (m := m)),
    counts_of_rule,dimensionRatio]
  cases m <;> rfl

theorem braided_perron_count : FusionModel.pseudoUnitaryBraidedRankCount.{u,v} 3 = 16 := by
  rw [FusionModel.pseudoUnitaryBraidedRankCount,
    Entry.pseudoUnitaryBraidedCount_eq_sum entry entries_separated rank_iff_supported]
  simp_rw [braidedPerronCount]
  decide +kernel

end RankThree
end CatLib
