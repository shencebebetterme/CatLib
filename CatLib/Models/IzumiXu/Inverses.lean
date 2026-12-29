/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:42:57 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.SparseSymbols

/-! # Invertibility of the Izumi–Xu associator

Both composites of the forward and reverse tables give the Kronecker
matrix on their respective ordered fusion paths.
-/

@[expose] public section
namespace CatLib.IzumiXu
open FusionMultiplicity.IntegerSymbols

set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

theorem rows (s : Branch) : (symbols s).Rows := by
  suffices h : @Rows 4 Coeff.R _ sparseAdd (symbols s) by
    rw [sparseAdd_eq] at h
    exact h
  cases s <;> unfold Rows <;> as_aux_lemma => decide +kernel

theorem columns (s : Branch) : (symbols s).Columns := by
  suffices h : @Columns 4 Coeff.R _ sparseAdd (symbols s) by
    rw [sparseAdd_eq] at h
    exact h
  cases s <;> unfold Columns <;> as_aux_lemma => decide +kernel

end CatLib.IzumiXu
