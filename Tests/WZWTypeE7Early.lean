/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:32:42 +08:00
-/
import CatLib.Modular.WZW.TypeE7Early

open CatLib.WZW TypeE7 DynkinType CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

example {k : ℕ} (hk : 1 ≤ k) (a : Weight .E₇ k) (x : Weight .E₇ (k+1))
    (he : x.degree = a.degree + eps 6) (h₁ : a.val 1 = 1) (h₃ : a.val 3 = 0)
    (h₄ : a.val 4 = 0) (h₅ : a.val 5 = 0) (h₆ : a.val 6 = 0)
    {m : ℕ} (f : Fin m → Weight .E₇ (k+1))
    (e : a.integrableModule ⊗ (vector hk).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = x := by
  exact early_occurs hk a x 6 he (by simp [h₁,h₃,h₄,h₅,h₆]) f e

#print axioms CatLib.WZW.MinusculePath.occurs
#print axioms CatLib.WZW.TypeE7.early_occurs
