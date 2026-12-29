/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:31:33 +08:00
-/
import CatLib.Classification.Modular.DataClasses
import CatLib.Classification.Modular.MatrixRecognition
import CatLib.Classification.Modular.UnmarkedData
import CatLib.Classification.Modular.PositiveFiber
import CatLib.Classification.RankFour.Modular.VacuumShift
import CatLib.Models.SlTwo.VacuumShift

/-! Exercise the prescribed bijection, the classification and its
counts. The two counterexamples detect a missing vacuum hypothesis
even for a second ribbon on the same category. -/

open CatLib CategoryTheory CatLib.FusionCenter
noncomputable section
namespace ModularDataLiftTest

section
variable {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {s : RibbonStructure D}

example (hr : r.IsModular ℂ) (h : Nat.card (SimpleClass C) ≤ 5)
    (e : ModularDataEquiv ℂ r s) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv i = e.labels i := by
  obtain ⟨E,w,a⟩ := e.lifts_of_rank_le_five hr h
  exact ⟨E,w,fun i => congrArg (fun f => f i) a⟩

example (hr : r.IsModular ℂ) (hs : s.IsModular ℂ)
    (h : Nat.card (SimpleClass C) ≤ 3)
    (e : TensorCategory.HaveSameModularData ℂ r.θ s.θ) :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ :=
  (RibbonStructure.equivalent_iff_same_data_of_rank_le_three hr hs h).mpr e

example (hr : r.IsModular ℂ) (hs : s.IsModular ℂ)
    (h : Nat.card (SimpleClass C) ≤ 5)
    (e : TensorCategory.HaveSameModularData ℂ r.θ s.θ) :
    Nonempty (LinearBraidedEquivalence ℂ C D) :=
  e.braided_of_rank_le_five hr hs h

example {I : Type*} [Fintype I] [DecidableEq I] {A : ModularDatum ℂ I}
    (h : Fintype.card I = 5) (Q : A.Categorification C) (R : A.Categorification D) :
    ∃ E : LinearBraidedEquivalence ℂ C D, ∀ i,
      SimpleClass.equivOfEquivalence E.equiv (Q.indices i) = R.indices i := by
  obtain ⟨E,_,a⟩ := Q.equivalence_on_labels R h.le
  exact ⟨E,a⟩

end

example :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : BraidedFusionCategory ℂ C)
      (r s : RibbonStructure C), Nat.card (SimpleClass C) = 4 ∧
      TensorCategory.HaveSameModularData ℂ r.θ s.θ ∧ ¬ Nonempty (ModularDataEquiv ℂ r s) := by
  obtain ⟨C,c,b,r,s,n,m,_,_,_,h,t⟩ := LowRankPointed.toricCode_vacuum_shift
  exact ⟨C,c,b,r,s,n,h,fun f => t
    ((RibbonStructure.equivalent_iff_modularDataEquiv m (n.trans_le (by decide))).mpr f)⟩

example :
    ∃ r s : RibbonStructure (SlTwo.SU2 4),
      TensorCategory.HaveSameModularData ℂ r.θ s.θ ∧ ¬ Nonempty (ModularDataEquiv ℂ r s) := by
  obtain ⟨r,s,n,m,_,_,_,h,t⟩ := SlTwo.SU2.rankFive_vacuum_shift
  exact ⟨r,s,h,fun f => t ((RibbonStructure.equivalent_iff_modularDataEquiv m n.le).mpr f)⟩

example (d : ModularRankModel.Positive.Data.{2} 4) :
    Nat.card (ModularRankModel.Positive.Fiber d) = 1 :=
  ModularRankModel.Positive.card_fiber (by decide) d

example : Nat.card (ModularRankModel.Classes.{2} 5) = 26 := by
  rw [← ModularRankModel.card_matrixClasses (by decide : 5 ≤ 5)]
  exact RealizedMatrices.exact_counts.2.2.2.2

end ModularDataLiftTest

#print axioms SlTwo.LevelFour.ribbon_of_three_entries
#print axioms ModularDataEquiv.lifts_of_even
#print axioms ModularDataEquiv.lifts_of_rank_le_five
#print axioms ModularDatum.standardEntries_iff_categorification
#print axioms ModularRankModel.matrixClassesEquiv
#print axioms RealizedMatrices.exact_counts
#print axioms ModularRankModel.Positive.card_fiber
#print axioms SMatrixEquiv.vacuum_square
#print axioms ModularDataEquiv.lift_unmarked
#print axioms RibbonStructure.same_data_iff_translated_equivalence
#print axioms RibbonStructure.equivalent_iff_same_data_of_rank_le_three
#print axioms LowRankPointed.toricCode_vacuum_shift
#print axioms SlTwo.SU2.rankFive_vacuum_shift
