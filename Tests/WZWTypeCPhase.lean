/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:16:54 +08:00
-/
import CatLib.Modular.WZW.TypeCPhase

open CatLib.WZW CatLib.WZW.DynkinType CatLib.WZW.TypeC

variable {n k : ℕ} (hn : 2 ≤ n)
local notation "T" => C n hn

example (a : Weight (T) k) (i j : Fin n) :
    letter hn k a.val i * letter hn k a.val j ≠ 1 := by
  intro h
  exact letter_ne_inv hn k a i j (eq_inv_of_mul_eq_one_left h)

example (hk : 1 ≤ k) (r : ℕ) (hr : r ≤ n) (j : Fin n) :
    letter hn k (exterior hn hk r).val j =
      v hn k ^ (n - j.val + if j.val < r then 1 else 0) := by
  rw [letter_eq, position_exterior hn hk r hr]

#print axioms letter_shift
#print axioms letter_shift_neg
#print axioms letter_eq
#print axioms letter_ne_inv
#print axioms letter_injective
