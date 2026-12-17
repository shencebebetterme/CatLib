/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:01:18 +08:00
-/
import CatLib.Modular.WZW.ClosedSemisimple

open CatLib CatLib.WZW CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
noncomputable section

example (k : ℕ) (hk : 1 ≤ k) (a b : Weight .F₄ k)
    (hs : DynkinType.F₄.level a.val + DynkinType.F₄.level b.val = k + 1) :
    ∃ (n : ℕ) (f : Fin n → Weight .F₄ (k+1)),
      Nonempty (a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk) :=
  a.tensor_decomposition_closed hk b hs.le

example (t : DynkinType) (k : ℕ) (hk : 1 ≤ k) (a : Weight t (k+1)) :
    Simple (a.closedModule hk) := inferInstance

#print axioms DynkinType.LongestAction.loop_top
#print axioms DynkinType.exists_probe_ne
#print axioms Weight.closed_extension_split
#print axioms DynkinType.BoundedAbove.decomposition_closed
#print axioms Weight.tensor_decomposition_closed
