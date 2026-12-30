/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:10:22 +08:00
-/
module

public import CatLib.Classification.Modular.LowRankPerron
public import CatLib.Classification.Modular.PositiveRows
public import CatLib.Classification.Modular.PositiveFiber

/-! # Exact counts of positive modular categories and data through rank five

The equivalence on categories may forget twists because the positive ribbon
is unique. The equivalence on data is simultaneous relabeling of S and T.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel.Positive
open CategoryTheory FusionTable LowRankModular
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
universe u
variable {n : ℕ}

/-- Explicit cardinality for use both on representatives and on data. -/
def counts : ℕ → ℕ
  | 1 => 1
  | 2 => 4
  | 3 => 12
  | 4 => 18
  | 5 => 10
  | _ => 0

private theorem card_rows {ι : Type*} [Fintype ι] (a : ι → Entry)
    (rank : ∀ i, (a i).rank = n) (sep : Entry.Separated a)
    (cover : ∀ P : ModularRankModel.{1} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (a i).table) (hi : n ≤ 5) :
    Nat.card (Classes.{u} n) =
      ∑ i, BraidedRealization.nondegeneratePseudoCount (a i).laws := by
  rw [Nat.card_congr (classesResize.{u,1} n)]
  exact card_eq_sum a rank sep cover fun i P =>
    ribbon_through_five P.property ((P.val.rank.trans (rank i)).trans_le hi)

theorem card_one : Nat.card (Classes.{u} 1) = 1 := by
  have cover (P : ModularRankModel.{1} 1) :
      ∃ i, Relabels (categoryRule ℂ P.carrier) (RankOne.entry i).table := by
    obtain ⟨i,⟨d⟩⟩ := (RankOne.rank_iff_supported ⟨P.carrier⟩).mp
      ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _))
    exact ⟨i,(show Realization ℂ (RankOne.entry i).laws from ⟨P.carrier,d⟩).relabels⟩
  rw [card_rows RankOne.entry (fun _ => rfl) RankOne.entries_separated cover (by decide)]
  simpa using RankOne.nondegeneratePerronCount

theorem card_by_rows (lo : 2 ≤ n) (hi : n ≤ 5) :
    Nat.card (Classes.{u} n) =
      ∑ i, LowRankRules.modularPerronCounts (LowRankRules.modularRow n i) := by
  rw [card_rows (rows n) (rank lo hi) (separated lo hi) (model_cover lo hi) hi]
  exact Finset.sum_congr rfl fun i _ => LowRankRules.modularRowCount lo hi i

theorem card_classes (hi : n ≤ 5) : Nat.card (Classes.{u} n) = counts n := by
  by_cases h : n = 0
  · subst n
    let : IsEmpty (Positive.{u} 0) :=
      ⟨fun P => Fin.elim0 (P.val.numbering.symm (fusionUnitClass ℂ))⟩
    exact Nat.card_of_isEmpty
  by_cases e : n = 1
  · subst n
    exact card_one
  have lo : 2 ≤ n := by omega
  rw [card_by_rows lo hi]
  interval_cases n <;> decide +kernel

def classesEquivData (hi : n ≤ 5) : Classes.{u} n ≃ Data.{u} n :=
  Equiv.ofBijective modularData (modularData_bijective hi)

theorem card_data (hi : n ≤ 5) : Nat.card (Data.{u} n) = counts n :=
  (Nat.card_congr (classesEquivData hi).symm).trans (card_classes hi)

end CatLib.ModularRankModel.Positive
