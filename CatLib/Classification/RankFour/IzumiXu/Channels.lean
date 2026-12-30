/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:14:39 +08:00
-/
module

public import CatLib.Models.IzumiXu.Shape
public import CatLib.Models.IzumiXu.Catalog

/-! # The Grothendieck table of each Izumi–Xu row -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

/-- The recoupling category has the catalogue table independently of
which associator realizes the multiplicity spaces. -/
theorem category_table (R : Solution s) :
    categoryTable ℂ (R.numbering ordering) = (row s).table := by
  rw [← catalog]
  funext a b c
  change _ = categoryTable ℂ ((recoupling s).numbering ordering) a b c
  rw [Rules.Recoupling.categoryTable_numbering,Rules.Recoupling.categoryTable_numbering]

theorem table_dualPair :
    (row s).table = RankFour.dualPairTable s.mult 1 0 0 0 1 := by
  cases s <;> rfl

end CatLib.IzumiXu.Classification
