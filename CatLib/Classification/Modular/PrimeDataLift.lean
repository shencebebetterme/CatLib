/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:04:42 +08:00
-/
module

public import CatLib.Classification.Modular.ModelDataLift
public import CatLib.Classification.Modular.MatrixCriteria
public import CatLib.Classification.RankTwo.Modular.DataLift
public import CatLib.Models.Ising.DataClassification
import CatLib.FusionCategory.PointedCriterion

/-! # Lifts for the prime modular fusion rules in small rank -/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv
open CategoryTheory ModularData FusionTable ModularDatum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}
    (e : ModularDataEquiv ℂ r s) (hm : r.IsModular ℂ)

include hm

private theorem pointed_entry (a : FusionTable.Entry)
    (h : Relabels (categoryRule ℂ C) a.table)
    (inv : ∀ i j, a.table i (a.dual i) j = (if j = a.unit then 1 else 0) ∧
      a.table (a.dual i) i j = (if j = a.unit then 1 else 0)) : e.Lifts := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨p,u,t⟩ := number_table (Equiv.refl _) (u := fusionUnitClass ℂ) rfl a.laws h
  change categoryTable ℂ p = a.table at t
  apply e.lifts_of_pointed hm
  apply pointed_of_table_inverses p u a.dual
  · rw [t]
    exact fun i j => (inv i j).1
  · rw [t]
    exact fun i j => (inv i j).2

private theorem even_entry {k : ℕ} (odd : k % 2 = 1) (pos : 3 ≤ k)
    (h : Relabels (categoryRule ℂ C) (SlTwo.evenTable k)) : e.Lifts := by
  obtain ⟨p,_,t⟩ := number_table (Equiv.refl _) (u := fusionUnitClass ℂ) rfl
    (SlTwo.evenTable_laws k) h
  exact e.lifts_of_even hm odd pos p t

private theorem ising_entry
    (h : Relabels (categoryRule ℂ C) (RankThree.table .ising)) : e.Lifts := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  obtain ⟨Q⟩ := (categorification_iff_relabels ℂ (RankThree.table_laws .ising)).mpr h
  let R : Ising.Marking D := (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .ising) D _
    ((e.table hm Q.indices).trans (Ising.Marking.table Q))).identification
  exact Ising.Marking.lift_data Q R r s e.labels (fun i j => (e.entry i j).symm)
    (fun i => (e.twist i).symm)

open PrimeModularRule in
/-- Every permutation preserving the modular data of a category in
one of the small prime rows is induced by a ribbon equivalence. The
target need not be marked or classified separately. -/
theorem lifts_of_standard_rule (h : IsStandardRule (categoryRule ℂ C)) : e.Lifts := by
  obtain ⟨a,h⟩ := h
  have card : Nat.card (SimpleClass C) = a.entry.rank :=
    (Nat.card_congr h.choose).trans (Nat.card_fin _)
  cases a with
  | fibonacci | cyclicTwo => exact e.lifts_of_rank_two hm card
  | cyclicThree => exact e.pointed_entry hm (entry .cyclicThree) h (by decide +kernel)
  | cyclicFour => exact e.pointed_entry hm (entry .cyclicFour) h (by decide +kernel)
  | kleinFour => exact e.pointed_entry hm (entry .kleinFour) h (by decide +kernel)
  | cyclicFive => exact e.pointed_entry hm (entry .cyclicFive) h (by decide +kernel)
  | ising => exact e.ising_entry hm h
  | adjointFive =>
    exact e.even_entry hm (k := 5) (by decide) (by decide)
      ((h.trans adjointFive_labels).trans (relabels_reindex _ (evenLabels 2)))
  | adjointSeven =>
    exact e.even_entry hm (k := 7) (by decide) (by decide)
      ((h.trans adjointSeven_labels).trans (relabels_reindex _ (evenLabels 3)))
  | adjointNine =>
    exact e.even_entry hm (k := 9) (by decide) (by decide)
      ((h.trans adjointNine_labels).trans (relabels_reindex _ (evenLabels 4)))
  | suTwoFour =>
    obtain ⟨p,_,t⟩ := number_table (Equiv.refl _) (u := fusionUnitClass ℂ) rfl
      (SlTwo.table_laws 4) (h.trans suTwoFour_labels)
    exact e.lifts_of_level_four hm p t
  | adjointThreeFour =>
    obtain ⟨p,_,t⟩ := number_table (Equiv.refl _) (u := fusionUnitClass ℂ) rfl
      (RankFive.table_laws .adjointSU3Level4) h
    exact e.lifts_of_adjoint_three hm p t

end CatLib.ModularDataEquiv
