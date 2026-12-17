/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:49:37 +08:00
-/
import CatLib.Modular.WZW.AlcoveSemisimple

open CatLib CatLib.WZW CategoryTheory Limits MonoidalCategory
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts

example (t : DynkinType) (k : ℕ) (X : t.TypeOneModules k) (h : DynkinType.LevelBound X) :
    IsFiniteSemisimple X := h.semisimple

example (k : ℕ) (a b : Weight .G₂ k)
    (h : DynkinType.G₂.level a.val + DynkinType.G₂.level b.val ≤ k) :
    ∃ (n : ℕ) (f : Fin n → Weight .G₂ k),
      Nonempty (a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).integrableModule) :=
  a.tensor_decomposition b h

#print axioms Weight.selfExtension_split
#print axioms Weight.extension_split
#print axioms DynkinType.LevelBound.decomposition
#print axioms Weight.tensor_decomposition
