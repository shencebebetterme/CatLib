/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:05 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Channels
public import CatLib.Models.NearGroupFour.Coefficients
public import CatLib.FusionCategory.FusionMultiplicity.SparseSymbols

/-! # Orthogonality, unit and vacuum entries for both order-four groups

The two contractions give the identity matrices on the left and right
sets of fusion paths. All entries are checked before division by four.
-/

@[expose] public section
namespace CatLib.NearGroupFour

open Coeff FusionMultiplicity.IntegerSymbols

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

variable (s : Shape)

theorem rows : ((arithmetic s).symbols s).Rows := by
  suffices h : @Rows 5 R _ sparseAdd ((arithmetic s).symbols s) by
    rw [sparseAdd_eq] at h
    exact h
  cases s <;> unfold Rows <;> as_aux_lemma => decide +kernel

theorem columns : ((arithmetic s).symbols s).Columns := by
  suffices h : @Columns 5 R _ sparseAdd ((arithmetic s).symbols s) by
    rw [sparseAdd_eq] at h
    exact h
  cases s <;> unfold Columns <;> as_aux_lemma => decide +kernel

theorem triangle : ((arithmetic s).symbols s).Triangle (channels s) := by
  cases s <;> unfold Triangle <;> decide +kernel

theorem vacuum : (arithmetic s).Vacuum s := by
  cases s <;> unfold Arithmetic.Vacuum <;> decide +kernel

end CatLib.NearGroupFour
