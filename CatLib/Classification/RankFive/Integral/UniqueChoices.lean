/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:18:34 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.RepresentationRows
public import CatLib.FusionCategory.Grading.DiagonalSupport
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.TensorCategory.Ribbon.UniquePivot

/-! # Actual ribbon choices on integral rank-five tensor realizations -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.IntegralRule
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- A unique braiding has one actual ribbon lift whenever diagonal
support forces the pivot and integrality supplies a positive structure. -/
theorem unique_choices (r : IntegralRule) {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = r.table)
    (a : r.table.DiagonalSupport) (exists_braiding : Nonempty (BraidedCategory C))
    (sub : Subsingleton (BraidedCategory C)) :
    Nonempty (Unique (BraidedCategory C)) ∧ Nonempty (Unique (RibbonChoices C)) := by
  let : Unique (BraidedCategory C) := @uniqueOfSubsingleton _ sub exists_braiding.some
  let := a.unique_pivot h
  let : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun b => letI := b; @uniqueOfSubsingleton _ (RibbonStructure.subsingleton_of_unique_pivot C)
      (r.exists_positive h).choose
  exact ⟨⟨inferInstance⟩,⟨(Equiv.sigmaUnique _ _).unique⟩⟩

end CatLib.RankFive.IntegralRule
