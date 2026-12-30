/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:43:57 +08:00
-/
module

public import CatLib.Classification.Modular.Categorifications
public import CatLib.Classification.RankThree.RepS3
public import CatLib.Classification.RankThree.EvenE6.Classes
public import CatLib.Classification.RankThree.EvenE6.NoBraiding
public import CatLib.Classification.RankThree.MainTheorem

/-! # All tensor, braided and ribbon classes in ranks two and three

The counts range over unnumbered complex fusion categories. In contrast
to counting modular realizations, the braided count allows a nontrivial
symmetric center. The tensor count includes each of the four even E₆
categories as well as the two tensor twists of Rep(S₃) without a braiding.
-/

@[expose] public section
universe u v

noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Count tensor, braided and ribbon equivalence classes at fixed rank. -/
def FusionModel.rankCounts (n : ℕ) : ℕ × ℕ × ℕ :=
  counts.{u,v} (fun P => Nat.card (SimpleClass P.carrier) = n)

namespace RankTwo
open LowRankModular

theorem rank_iff_supported (P : FusionModel ℂ) :
    Nat.card (SimpleClass P.carrier) = 2 ↔ Entry.Supported (rows 2) P := by
  refine ⟨fun h => ?_, Entry.rank_of_supported _ (rank (by decide) (by decide))⟩
  let := SimpleClass.fintype ℂ P.carrier
  have hr : Fintype.card (SimpleClass P.carrier) = 2 := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨A⟩ := nonempty_presentation ℂ P.carrier hr
  have le := A.coefficient_le_one hr
  rcases show A.n = 0 ∨ A.n = 1 by omega with e|e
  · exact ⟨(0 : Fin 2), ⟨(Realization.ofTable ℂ (table_laws 0) P.carrier A.numbering
      (A.numbering_table.trans (congrArg table e))).identification⟩⟩
  exact ⟨(1 : Fin 2), ⟨(Realization.ofTable ℂ (table_laws 1) P.carrier A.numbering
    (A.numbering_table.trans (congrArg table e))).identification⟩⟩

theorem counts : FusionModel.rankCounts.{u,v} 2 = (4,8,12) :=
  (Entry.counts_eq_sum (rows 2) (separated (by decide) (by decide)) rank_iff_supported).trans
    ((categorificationCounts_eq_sum (by decide) (by decide)).symm.trans
      exact_categorification_counts.1)

end RankTwo

namespace RankThree

def entry (a : Model) : Entry := .ofLaws (table_laws a)

theorem entries_separated : Entry.Separated entry :=
  fun _ _ h => eq_of_isomorphic h

theorem rank_iff_supported (P : FusionModel ℂ) :
    Nat.card (SimpleClass P.carrier) = 3 ↔ Entry.Supported entry P := by
  refine ⟨fun h => ?_, Entry.rank_of_supported entry (n := 3) (P := P) (fun _ => rfl)⟩
  let := SimpleClass.fintype ℂ P.carrier
  exact (grothendieck_ring_classification (C := P.carrier)
    (by rwa [← Nat.card_eq_fintype_card])).exists

/-- All three counts by underlying rank-three based ring. -/
def realizationCounts : Model → ℕ × ℕ × ℕ
  | .pointed => (3,3,3)
  | .ising => (2,8,16)
  | .repS3 => (3,3,3)
  | .evenE6 => (4,0,0)
  | .evenSU2Five => (3,6,6)

theorem counts_of_rule (a : Model) : (entry a).counts = realizationCounts a := by
  cases a
  · exact LowRankModular.counts_of_prime_rule .cyclicThree
  · exact LowRankModular.counts_of_prime_rule .ising
  · obtain ⟨t,b,r⟩ := RepS3.card_classes
    exact Prod.ext t (Prod.ext b r)
  · let : IsEmpty (BraidedRealization.{1,0} ℂ (table_laws .evenE6)) :=
      EvenE6.no_braided_realization
    let : IsEmpty (RibbonRealization.{1,0} ℂ (table_laws .evenE6)) :=
      ⟨fun P => isEmptyElim P.toBraidedRealization⟩
    exact Prod.ext EvenE6.tensor_card (Prod.ext Nat.card_of_isEmpty Nat.card_of_isEmpty)
  · exact LowRankModular.counts_of_prime_rule .adjointFive

theorem counts : FusionModel.rankCounts.{u,v} 3 = (15,20,28) := by
  rw [FusionModel.rankCounts, Entry.counts_eq_sum entry entries_separated rank_iff_supported]
  simp_rw [counts_of_rule]
  decide +kernel

end RankThree
end CatLib
