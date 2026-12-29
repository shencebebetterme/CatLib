/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:31:35 +08:00
-/
module

public import CatLib.Classification.Modular.WittRanks
public import CatLib.FusionCategory.Witt.ProductRibbon
public import CatLib.FusionCategory.Witt.PointedLabelClasses

/-! # Explicit presentations at a prescribed rank

The ranks multiply on actual Deligne products. A pointed presentation
in the small-rank range is realized by one of the metric models equipped
with its positive ribbon.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory LowRankModular Witt Signature.Pointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem LowRankModular.model_mem_wittAt {X : Witt.Model ℂ} (r : RibbonStructure X.C)
    {n : ℕ} (h : Nat.card (SimpleClass X.C) = n) : classOf X ∈ wittAt n := by
  rw [← NondegenerateBraidedFusion.wittClass_model]
  exact mem_wittAt (r.isModular_of_isMugerNondegenerate ℂ X.nd) h

theorem LowRankPointed.Label.mem_wittAt (a : LowRankPointed.Label) :
    a.witt.val ∈ wittAt a.rank :=
  model_mem_wittAt (X:=a.wittModel) a.positive.ribbon a.rank_model

namespace LowRankModular
variable {m n : ℕ} {x y : WittGroup ℂ}

theorem pointed_mem_wittAt (lo : 2 ≤ n) (hi : n ≤ 5) (p : Presents x n) :
    x ∈ wittAt n := by
  obtain ⟨i,rfl,rfl⟩ := (LowRankPointed.presents_iff_row lo hi).mp p
  obtain ⟨a,rfl⟩ := LowRankPointed.wittRow_surjective i
  rw [LowRankPointed.Label.wittRow_value,LowRankPointed.Label.wittRow_rank]
  exact a.mem_wittAt

/-- Adding classes with ranks m and n produces a class of rank mn. -/
theorem add_mem_wittAt (a : x ∈ wittAt m) (b : y ∈ wittAt n) : x+y ∈ wittAt (m*n) := by
  obtain ⟨P,rfl⟩ := mem_wittAt_iff.mp a
  obtain ⟨Q,rfl⟩ := mem_wittAt_iff.mp b
  let A : Witt.Model ℂ :=
    RibbonStructure.IsModular.nondegenerateModel (r:=P.twist) P.modular.modular
  let B : Witt.Model ℂ :=
    RibbonStructure.IsModular.nondegenerateModel (r:=Q.twist) Q.modular.modular
  let p := A.tensorProduct B
  rw [show P.wittClass = classOf A from NondegenerateBraidedFusion.wittClass_model A,
      show Q.wittClass = classOf B from NondegenerateBraidedFusion.wittClass_model B,p.add]
  apply model_mem_wittAt (X:=A.tensor B) (p.ribbon P.twist Q.twist)
  rw [← Nat.card_congr p.simplePairs.1,Nat.card_prod]
  exact congrArg₂ (· * ·) P.rank_eq Q.rank_eq

end LowRankModular
end CatLib
