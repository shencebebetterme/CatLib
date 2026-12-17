/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:23:55 +08:00
-/
import CatLib.Modular.WZW.TypeFEarly

open CatLib.WZW TypeF DynkinType CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

example {k : ℕ} (hk : 1 ≤ k) (a : Weight .F₄ k) (x : Weight .F₄ (k+1))
    (he : x.degree = a.degree + eps 3)
    (h₁ : a.val 1 = 1) (h₂ : a.val 2 = 0) (h₃ : a.val 3 = 0)
    {m : ℕ} (f : Fin m → Weight .F₄ (k+1))
    (e : a.integrableModule ⊗ (vector hk).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = x :=
  early_occurs hk a x 3 he (Or.inr (Or.inr (Or.inr ⟨rfl,h₁,h₂,h₃⟩))) f e

#print axioms CatLib.WZW.TypeF.early_occurs
