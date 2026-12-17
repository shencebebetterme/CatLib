/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:26:10 +08:00
-/
import CatLib.Modular.WZW.TypeE7Fusion

open CatLib.WZW DynkinType TypeE7
open scoped Classical

example {k : ℕ} (hk : 1 ≤ k) : Nat.card (vector hk).Orbit = 56 := vector_card hk

example {k : ℕ} (hk : 1 ≤ k) (a c : Weight .E₇ k)
    (i : Bool × Fin 28) (he : c.degree = a.degree + step i) :
    E₇.verlinde k (vector hk) a c = 1 := by
  rw [vector_verlinde hk,ite_eq_left ⟨i,he⟩]

#print axioms CatLib.WZW.TypeE7.vector_card
#print axioms CatLib.WZW.TypeE7.vector_verlinde
#print axioms CatLib.WZW.TypeE7.vector_summand
#print axioms CatLib.WZW.TypeE7.vector_probe
#print axioms CatLib.WZW.TypeE7.reverse_vector
