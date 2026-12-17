/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:31:04 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDLetter

/-! # The two top exterior labels in type D -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => D n hn

/-- Twice the spin weight at the penultimate node. -/
def opposite : Weight (T) k :=
  ⟨Pi.single (spinNode hn false) 2, by simpa [level,Pi.single_apply,spin_comark] using hk⟩

/-- The columns of height strictly below `n` are independent of sign. -/
def column (r : ℕ) (s : Bool) : Weight (T) k :=
  if r = n ∧ s = false then opposite hn hk else exterior hn hk r

@[simp] theorem column_true (r : ℕ) : column hn hk r true = exterior hn hk r := by
  simp [column]

@[simp] theorem column_opposite : column hn hk n false = opposite hn hk := by simp [column]

theorem column_lt {r : ℕ} (h : r < n) (s : Bool) :
    column hn hk r s = exterior hn hk r := by simp [column,h.ne]

theorem column_top (s : Bool) : (column hn hk n s).val = Pi.single (spinNode hn s) 2 := by
  cases s with
  | false => rw [column_opposite]; rfl
  | true =>
    rw [column_true]
    ext i
    simp only [exterior,exteriorLabel,rank,Pi.single_apply,spinNode,Fin.ext_iff]
    split_ifs <;> omega

end CatLib.WZW.TypeD
