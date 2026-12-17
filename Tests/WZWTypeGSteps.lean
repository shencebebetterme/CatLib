/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:09:10 +08:00
-/
import CatLib.Modular.WZW.TypeGTwistShift
import CatLib.Modular.WZW.TypeGVectorClosure

open CatLib.WZW CatLib.WZW.TypeG CatLib.WZW.DynkinType

example : position 0 = ![5,4,1] := by decide

example {k : ℕ} (a : Weight .G₂ k) (i : Fin 3) :
    v k * letter k a.val i ≠ 1 := (letter_bounds k a).2.2.2 i

example (k : ℕ) (a : Weight .G₂ k) (x : Weight .G₂ (k+1)) (i : Fin 3)
    (h : x.degree = a.degree + eps i) : closedTwist k x ≠ a.twist := by
  rw [twist_shift k a x i h]
  exact fun e => (letter_bounds k a).2.2.2 i
    (mul_left_cancel₀ a.twist_ne_zero (e.trans (mul_one _).symm))

#print axioms TypeG.vector_induction
#print axioms TypeG.survivingClosed_of_shifts
#print axioms TypeG.letter_bounds
#print axioms TypeG.twist_shift
