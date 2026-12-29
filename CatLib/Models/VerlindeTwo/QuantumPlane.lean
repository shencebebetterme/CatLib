/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:50:35 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorOperators
import Mathlib.Tactic.FinCases

/-! # The two summands of a level-two root coproduct

The same ordered coproduct works for arbitrary Weyl modules. Here each
summand is already nilpotent of order three, even before specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
open QuantumGroup QuantumSL2Generator Matrix
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (q : k) (a b : Weight) (d : RootOperator)

theorem action_cube : action q a d.gen ^ 3 = 0 := by
  cases d <;> cases a <;> ext i j <;>
    simp only [BasisIndex, highest] at i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, BasisIndex, highest, Fin.sum_univ_succ,
      action, RootOperator.gen]

theorem firstTerm_cube : firstTerm q a b d ^ 3 = 0 :=
  Operators.firstTerm_pow_eq_zero _ _ _ (action_cube q a d) (action_cube q b d)

theorem secondTerm_cube : secondTerm q a b d ^ 3 = 0 :=
  Operators.secondTerm_pow_eq_zero _ _ _ (action_cube q a d) (action_cube q b d)

variable {q}

theorem quantumPlane_relation (hq : IsPrimitiveRoot q 8) (a b : Weight) (d : RootOperator) :
    secondTerm q a b d * firstTerm q a b d =
    QuantumGroup.weight (parameter hq) (-2) • (firstTerm q a b d * secondTerm q a b d) := by
  unfold firstTerm secondTerm
  rw [action_eq_weyl hq, action_eq_weyl hq]
  exact Operators.quantumPlane _ _ _ _ (Weyl.conjugate_F _ _) (Weyl.conjugate_E _ _)

end CatLib.VerlindeTwo
