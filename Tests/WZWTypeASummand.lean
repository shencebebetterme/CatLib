/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:14:14 +08:00
-/
import CatLib.Modular.WZW.TypeASummand

/-! # Type A letter criterion for summands and numerical Verlinde support -/

open CatLib CatLib.WZW CatLib.WZW.TypeA CategoryTheory MonoidalCategory
open scoped Classical
noncomputable section
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (a : Weight (.A n hn) k)

example (c : Weight (.A n hn) (k+1))
    (f : c.closedModule hk ⟶ a.integrableModule ⊗ (exterior hn hk 1).integrableModule) (hf : f ≠ 0) :
    ∃ j : Fin (n+1), c.degree = a.degree + eps j :=
  vector_summand hn hk a c f hf

example (c : Weight (.A n hn) k) :
    (DynkinType.A n hn).verlinde k (exterior hn hk 1) a c =
      if ∃ j : Fin (n+1), c.degree = a.degree + eps j then 1 else 0 :=
  vector_verlinde hn hk a c

#print axioms vector_summand
#print axioms vector_multiplicity
#print axioms vector_verlinde
