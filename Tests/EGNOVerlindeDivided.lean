/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:27 +08:00
-/
import CatLib.Models.VerlindeTwo.DividedIntertwining

open CatLib.QuantumSL2
open CatLib QuantumGroup VerlindeTwo VerlindeTwo.Weight

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c : Weight) (d : RootOperator) (n : ℕ)

example : pairDividedPower hq a b d n * inc q a b c = inc q a b c * dividedPower hq c d n :=
  inc_dividedPower hq a b c d n

example : proj q a b c * pairDividedPower hq a b d n = dividedPower hq c d n * proj q a b c :=
  proj_dividedPower hq a b c d n

-- Ordinary fourth powers vanish, but the fourth divided powers need not.
include hq in
example : pairAction q a b d.gen ^ 4 = 0 := by
  rw [pairAction_pow hq,factorial_four,zero_smul]

example : pairDividedPower hq vector vector .raise 4 (0,0) (2,2) = 1 := by
  rw [vector_raise_four,Matrix.single_apply_same]

example : pairDividedPower hq vector vector .lower 4 (2,2) (0,0) = 1 := by
  rw [vector_lower_four,Matrix.single_apply_same]

#print axioms QuantumPlane.add_pow
#print axioms QuantumPlane.pow_eq_dividedSum
#print axioms inc_weight
#print axioms proj_weight
#print axioms quantumPlane_relation
#print axioms factorial_four
#print axioms pairAction_pow
#print axioms pairDividedPower_of_lt
#print axioms pairDividedPower_eq_zero
#print axioms pairDividedPower_four
#print axioms pairDividedPower_four_eq_zero
#print axioms vector_raise_four
#print axioms vector_lower_four
#print axioms inc_dividedPower
#print axioms proj_dividedPower
