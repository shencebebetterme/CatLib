/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:03:56 +08:00
-/
import CatLib.Modular.WZW.TypeE8Fusion

open CatLib.WZW.TypeE8 CatLib.WZW.DynkinType

private theorem top_support {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun i => (adjoint hk).val i ≠ 0).card = 1 := by
  rw [adjoint_val]
  decide +kernel

example : E₈.verlinde 2 (adjoint le_rfl) (adjoint le_rfl) (adjoint le_rfl) = 0 := by
  rw [adjoint_verlinde_self,top_support,adjoint_level]
  norm_num

example {k : ℕ} (hk : 2 ≤ k) (h : 3 ≤ k) :
    E₈.verlinde k (adjoint hk) (adjoint hk) (adjoint hk) = 1 := by
  rw [adjoint_verlinde_self,top_support,adjoint_level,ite_eq_right (show 2 ≠ k by omega)]
  norm_num

#print axioms adjoint_probe
#print axioms adjoint_character
#print axioms adjoint_verlinde_all
