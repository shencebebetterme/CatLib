/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:06:35 +08:00
-/
import CatLib.Modular.WZW.TypeFInduction

/-! # Generation by F₄ short roots -/

open CatLib CatLib.WZW CatLib.WZW.TypeF
variable {k : ℕ}

example (hk : 1 ≤ k) : (vector hk).degree = step (true,0) := vector_degree hk

example (a : Weight .F₄ k) (h : 0 < DynkinType.F₄.level a.val) :
    ∃ (b : Weight .F₄ k) (j : Fin 12), a.degree = b.degree + step (true,j) ∧
      DynkinType.F₄.level b.val + 1 = DynkinType.F₄.level a.val := label_step a h

example (P : Weight .F₄ k → Prop) (unit : P (Weight.vacuum .F₄ k))
    (add : ∀ (a b : Weight .F₄ k) j, b.degree = a.degree + step j → P a → P b) :
    ∀ a, P a := vector_induction add unit

#print axioms graph_weights
#print axioms step_in_graph
#print axioms vector_induction
