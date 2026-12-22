/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:19:30 +08:00
-/
module

public import CatLib.Models.Haagerup.Symbols

/-! # Sliding invertible labels across the Haagerup associator -/

@[expose] public section
namespace CatLib.Haagerup
open Coeff
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def shift (r : Bool) : Equiv.Perm Label where
  toFun i := ⟨(i.val + (if r && decide (i.val ≥ 3) then 2 else 1))%3 +
    (if i.val < 3 then 0 else 3), by split_ifs <;> omega⟩
  invFun i := ⟨(i.val + (if r && decide (i.val ≥ 3) then 1 else 2))%3 +
    (if i.val < 3 then 0 else 3), by split_ifs <;> omega⟩
  left_inv := by revert r; decide +kernel
  right_inv := by revert r; decide +kernel

abbrev L := shift false
abbrev Rg := shift true

private theorem slides : ∀ a b c d x y : Label,
    entry (L a) b c (L d) (L x) y = entry a b c d x y ∧
    entry a b (Rg c) (Rg d) x (Rg y) = entry a b c d x y ∧
    entry (Rg a) (L.symm b) c d x (L.symm y) = entry a b c d x y ∧
    entry a (Rg b) (L.symm c) d (Rg x) y = entry a b c d x y := by
  decide +kernel

theorem slide_left (i : Bool) (a b c d x y : Label) :
    symbol i (L a) b c (L d) (L x) y = symbol i a b c d x y := by
  rw [symbol,num,(slides a b c d x y).1]; rfl

theorem slide_right (i : Bool) (a b c d x y : Label) :
    symbol i a b (Rg c) (Rg d) x (Rg y) = symbol i a b c d x y := by
  rw [symbol,num,(slides a b c d x y).2.1]; rfl

theorem slide_first (i : Bool) (a b c d x y : Label) :
    symbol i (Rg a) (L.symm b) c d x (L.symm y) = symbol i a b c d x y := by
  rw [symbol,num,(slides a b c d x y).2.2.1]; rfl

theorem slide_second (i : Bool) (a b c d x y : Label) :
    symbol i a (Rg b) (L.symm c) d (Rg x) y = symbol i a b c d x y := by
  rw [symbol,num,(slides a b c d x y).2.2.2]; rfl

end CatLib.Haagerup
