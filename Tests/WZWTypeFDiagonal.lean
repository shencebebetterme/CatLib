/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:16:44 +08:00
-/
import CatLib.Modular.WZW.TypeFDiagonal

/-! # Diagonal multiplicities for the F₄ vector representation -/

open CatLib CatLib.WZW TypeF CategoryTheory MonoidalCategory Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (hk : 1 ≤ k) (a : Weight .F₄ k)
local notation "H" => a.integrableModule ⟶ a.integrableModule ⊗ Weight.integrableModule (vector hk)

example (h₂ : a.val 2 = 0) (h₃ : a.val 3 = 0) : finrank ℂ (H) = 0 := by
  exact Nat.eq_zero_of_le_zero (by simpa only [h₂, h₃, ite_true] using diagonal_bound hk a)

example (h₂ : a.val 2 = 0) : finrank ℂ (H) ≤ 1 := by
  have h := diagonal_bound hk a
  split_ifs at h <;> omega

example : finrank ℂ (H) ≤ 2 := by
  have h := diagonal_bound hk a
  split_ifs at h <;> omega

#print axioms Weight.diagonal_embedding
#print axioms TypeF.diagonal_bound
