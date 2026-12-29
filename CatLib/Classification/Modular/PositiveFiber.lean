/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:16:18 +08:00
-/
module

public import CatLib.Classification.Modular.DataLift
public import CatLib.FusionCategory.Finiteness.ModularDataFiber

/-! # Positive modular data have singleton fibers through rank five

For positive ribbon structures equivalence of the underlying braided
categories already respects the twists. In low rank every isomorphism
of their modular data comes from such an equivalence.
-/

@[expose] public section
namespace CatLib.ModularRankModel.Positive
open CategoryTheory
universe u
variable {n : ℕ}

theorem modularData_bijective (h : n ≤ 5) :
    Function.Bijective (modularData.{u} (n := n)) := by
  refine ⟨?_,modularData_surjective⟩
  intro x y
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  change modularData (classOf X) = modularData (classOf Y) → classOf X = classOf Y
  rw [modularData_eq,classOf_eq]
  rintro ⟨e⟩
  have hc := (Nat.card_congr X.val.numbering.symm).trans (Nat.card_fin _)
  obtain ⟨E,_,_⟩ := e.lifts_of_rank_le_five X.val.modular.modular (hc.trans_le h)
  exact ⟨E⟩

/-- This specializes the all-rank finiteness theorem for a fixed
positive modular datum to an exact number of braided classes. -/
theorem card_fiber (h : n ≤ 5) (d : Data.{u} n) : Nat.card (Fiber d) = 1 := by
  obtain ⟨x,hx⟩ := modularData_surjective d
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨x,hx⟩⟩⟩
  intro y z
  exact Subtype.ext ((modularData_bijective h).1 (y.property.trans z.property.symm))

end CatLib.ModularRankModel.Positive
