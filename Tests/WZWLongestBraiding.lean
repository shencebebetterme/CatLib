/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:25:56 +08:00
-/
import CatLib.Modular.WZW.LongestHexagon
import CatLib.Modular.WZW.LongestAction

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

example (t : DynkinType) (k : ℕ) (hl : t.lacing = 1) :
    BraidedCategory (t.longestAction_simply_laced k hl).cactus.good.FullSubcategory :=
  inferInstance

example (k : ℕ) (a : Weight .E₈ k) :
    (DynkinType.E₈.longestAction_simply_laced k rfl).cactus.good a.integrableModule :=
  (DynkinType.E₈.longestAction_simply_laced k rfl).good a

example (n k : ℕ) (hn : 4 ≤ n) (a b : Weight (.D n hn) k) :
    ((DynkinType.D n hn).longestAction_simply_laced k rfl).cactus.good
      (a.integrableModule ⊗ b.integrableModule) := by
  let h := (DynkinType.D n hn).longestAction_simply_laced k rfl
  exact h.cactus.good_tensor (h.good a) (h.good b)

example (k : ℕ) (a b : Weight (.A 2) k) :
    a.integrableModule ⊗ b.integrableModule ≅ b.integrableModule ⊗ a.integrableModule :=
  ((DynkinType.A 2).longestAction_simply_laced k rfl).crossing _ _

#print axioms DynkinType.longestAction_simply_laced
#print axioms DynkinType.longestLinear_cactus
#print axioms DynkinType.LongestAction.cactus
#print axioms DynkinType.LongestAction.good
