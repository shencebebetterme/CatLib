/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:16:02 +08:00
-/
module

public import CatLib.Classification.LowRankBraidedUnitary
public import CatLib.Classification.Modular.UnitaryClasses
public import CatLib.Classification.Modular.LowRankPerron
public import CatLib.Classification.UnitaryBraidedFamilies

/-! # Counting unitary braided and ribbon categories in low rank

These are actual unitary equivalence classes. Equivalences preserve the
daggers and have unitary tensorators. The same table also records the
subfamily with nonsingular S-matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankRules
open CategoryTheory FusionTable UnitaryFusionModel TensorCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v

/-- Complete row-by-row census of unitary braided, unitary ribbon
and unitary modular equivalences, in that order. -/
theorem unitary_row_counts (a : Row) :
    (UnitaryBraidedRealization.unitaryBraidedCount (entry a).laws,
      UnitaryRibbonRealization.unitaryRibbonCount (entry a).laws,
      UnitaryModularRealization.unitaryModularCount (entry a).laws) =
      (braidedPerronCounts a,braidedPerronCounts a,modularPerronCounts a) := by
  have p (P : BraidedRealization.{1,0} ℂ (entry a).laws) :
      IsPseudoUnitary P.C → Nonempty (UnitaryModel P.C) :=
    (unitaryModel_iff (P.rank.trans_le (bounds a).2)).mpr
  rw [UnitaryBraidedRealization.unitaryBraidedCount_eq _ p,
    UnitaryRibbonRealization.unitaryRibbonCount_eq _ p,
    UnitaryModularRealization.unitaryModularCount_eq _ p,
    braidedPerronCount,modularPerronCount]

section

variable (s : ℕ → Prop) (hi : ∀ n, s n → n ≤ 5)

/-- Forget the unitary structure, keeping the full braiding, including
degenerate braidings. This applies to any set of ranks through five. -/
def unitaryBraidedClasses :
    Quotient (braidedRelation.{u,v} (fun P => s (Nat.card (SimpleClass P.carrier)))) ≃
      FusionModel.PseudoUnitaryBraidedClasses.{u,v}
        (fun P => s (Nat.card (SimpleClass P.carrier))) := by
  refine braidedPerronEquiv _ ?_ ?_
  · intro P Q e h
    obtain ⟨E,_,_,_⟩ := (isTensorEquivalent_iff ℂ P.carrier Q.carrier).mp e
    exact (Nat.card_congr (SimpleClass.equivOfEquivalence E)) ▸ h
  · intro P h _
    exact (unitaryModel_iff (C := P.carrier) (hi _ h)).mpr

include hi in
theorem unitaryBraidedCount_eq :
    braidedCount.{u,v} (fun P => s (Nat.card (SimpleClass P.carrier))) =
      FusionModel.pseudoUnitaryBraidedCount.{u,v} (fun P => s (Nat.card (SimpleClass P.carrier))) :=
  Nat.card_congr (unitaryBraidedClasses s hi)

end

/-- Count both unitary braided and compatible unitary ribbon classes. -/
def braidedByRank : ℕ → ℕ
  | 1 => 1
  | 2 => 6
  | 3 => 16
  | 4 => 37
  | 5 => 41
  | _ => 0

theorem unitary_braided_count {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 5) :
    braidedCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) = n) = braidedByRank n := by
  rw [unitaryBraidedCount_eq (· = n) (fun _ e => e.trans_le hi)]
  interval_cases n
  · exact RankOne.braided_perron_count
  · exact RankTwo.braided_perron_count
  · exact RankThree.braided_perron_count
  · exact RankFour.braided_perron_count
  · exact RankFive.braided_perron_count

theorem unitary_ribbon_count {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 5) :
    ribbonCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) = n) = braidedByRank n :=
  (ribbonCount_eq _).trans (unitary_braided_count lo hi)

theorem unitary_braided_counts :
    braidedCount.{u,v} family = 100 ∧ ribbonCount.{u,v} family = 100 := by
  have h : braidedCount.{u,v} family = 100 :=
    (unitaryBraidedCount_eq.{u,v} (fun n => 2 ≤ n ∧ n ≤ 5) (fun _ w => w.2)).trans
      braided_perron_count.{u,v}
  exact ⟨h,(ribbonCount_eq family).trans h⟩

theorem unitary_braided_counts_through_five :
    braidedCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) = 101 ∧
    ribbonCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) = 101 := by
  have h := (unitaryBraidedCount_eq.{u,v} (· ≤ 5) (fun _ e => e)).trans
    braided_perron_count_through_five.{u,v}
  exact ⟨h,(ribbonCount_eq _).trans h⟩

end CatLib.LowRankRules
