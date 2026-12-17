/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:01:18 +08:00
-/
import CatLib.Modular.WZW.Gaussian

open CatLib.WZW

variable (t : DynkinType) (k : ℕ)

example (a : Weight t k) :
    t.gaussian k (Submodule.Quotient.mk a.shifted) /
      t.gaussian k (Submodule.Quotient.mk (Weight.vacuum t k).shifted) = a.twist := by
  rw [t.gaussian_shifted k a, mul_div_cancel_right₀ _ (t.gaussian_ne_zero k _)]

example (x : t.LevelGroup k) : ‖t.gaussian k (-x)‖ = 1 := by simp

#print axioms DynkinType.coroot_even
#print axioms DynkinType.gaussian
#print axioms DynkinType.gaussian_weyl
#print axioms DynkinType.gaussian_add
#print axioms DynkinType.gaussian_shifted
#print axioms DynkinType.twist_charge
