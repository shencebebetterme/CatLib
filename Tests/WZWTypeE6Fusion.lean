/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:40:11 +08:00
-/
import CatLib.Modular.WZW.TypeE6Fusion
import CatLib.Modular.WZW.TypeE6TwistShift
import CatLib.Modular.WZW.TypeE6Early

open CatLib.WZW DynkinType TypeE6
open scoped Classical

example {k : ℕ} (hk : 1 ≤ k) (s : Bool) : Nat.card (vector hk s).Orbit = 27 :=
  vector_card hk s

example {k : ℕ} (hk : 1 ≤ k) (s : Bool) (a c : Weight .E₆ k)
    (i : Fin 27) (he : c.degree = a.degree + step (s,i)) :
    E₆.verlinde k (vector hk s) a c = 1 := by
  rw [vector_verlinde hk s,ite_eq_left ⟨i,he⟩]

#print axioms CatLib.WZW.TypeE6.vector_card
#print axioms CatLib.WZW.TypeE6.vector_verlinde
#print axioms CatLib.WZW.TypeE6.vector_summand
#print axioms CatLib.WZW.TypeE6.vector_probe
#print axioms CatLib.WZW.TypeE6.reverse_vector
#print axioms CatLib.WZW.TypeE6.twist_shift
#print axioms CatLib.WZW.TypeE6.preferred_occurs
#print axioms CatLib.WZW.TypeE6.vector_induction
