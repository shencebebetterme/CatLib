/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:47:12 +08:00
-/
import CatLib.Modular.WZW.LevelBound

open CategoryTheory MonoidalCategory CatLib.WZW CatLib.WZW.DynkinType
open CatLib.QuantumGroup.Lusztig

variable {t : DynkinType} {k : ℕ}

example (X : t.TypeOneModules k) [Simple X] (h : LevelBound X) :
    ∃ a : Weight t k, Nonempty (X ≅ a.integrableModule) := h.simple

example (X : t.TypeOneModules k) (h : LevelBound X) (i : X.obj.Index)
    (hi : ∀ j, t.height (X.obj.p.degree j) ≤ t.height (X.obj.p.degree i)) :
    ∃ a : Weight t k, a.degree = X.obj.p.degree i ∧
      GradedHighest a.val X.obj (X.obj.p.basis i) := h.highest_basis i hi

example (a b : Weight t k) (hs : t.level a.val + t.level b.val ≤ k)
    {Z : t.TypeOneModules k} (f : Z ⟶ a.integrableModule ⊗ b.integrableModule) [Mono f] :
    LevelBound Z := (LevelBound.tensor a b hs).of_mono f

#print axioms LevelBound.highest
#print axioms LevelBound.simple
#print axioms LevelBound.extension
#print axioms LevelBound.tensor
