/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:53:46 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Intertwining
import Mathlib.Tactic.FinCases

/-! # Integer weights of the level-two Clebsch–Gordan maps

At a primitive eighth root the torus only sees weights modulo eight.
Between an alcove object and a pair of such objects, the two weights
differ by at most six. Hence intertwining K detects the integer grading.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open QuantumSL2Generator Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

/-- The integer weight of a divided-power basis vector. -/
def basisWeight (a : Weight) (i : BasisIndex a) : ℤ := (highest a : ℤ) - 2 * i.val

/-- Weights add on the tensor product. -/
def pairWeight (a b : Weight) (p : BasisIndex a × BasisIndex b) : ℤ :=
  basisWeight a p.1 + basisWeight b p.2

theorem basisWeight_bounds (a : Weight) (i : BasisIndex a) :
    -2 ≤ basisWeight a i ∧ basisWeight a i ≤ 2 := by
  have : highest a ≤ 2 := by cases a <;> decide
  unfold basisWeight
  omega

theorem pairWeight_bounds (a b : Weight) (p : BasisIndex a × BasisIndex b) :
    -4 ≤ pairWeight a b p ∧ pairWeight a b p ≤ 4 := by
  have := basisWeight_bounds a p.1
  have := basisWeight_bounds b p.2
  unfold pairWeight
  omega

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)
include hq

theorem torus_eq_zpow (a : Weight) (j : BasisIndex a) :
    torus q a j.val = q ^ basisWeight a j := by
  have hf := fourth hq
  cases a <;> simp only [BasisIndex, highest] at j <;>
    fin_cases j <;> norm_num [basisWeight, highest, torus, zpow_neg, inverse hq]
  grind

theorem action_K_diagonal (a : Weight) :
    action q a K = diagonal (fun i => q ^ basisWeight a i) := by
  ext i j
  simp [action,diagonal_apply,torus_eq_zpow hq]

theorem pairAction_K_diagonal (a b : Weight) :
    pairAction q a b K = diagonal (fun p => q ^ pairWeight a b p) := by
  simp [pairAction,action_K_diagonal hq,diagonal_kronecker_diagonal,
    pairWeight,zpow_add₀ (hq.ne_zero (by decide))]

theorem pairWeight_eq_of_zpow_eq {a b c : Weight} {p : BasisIndex a × BasisIndex b}
    {i : BasisIndex c} (h : q ^ pairWeight a b p = q ^ basisWeight c i) :
    pairWeight a b p = basisWeight c i := by
  have hn := hq.ne_zero (by decide)
  have hd := (hq.zpow_eq_one_iff_dvd (pairWeight a b p - basisWeight c i)).mp
    (by rw [zpow_sub₀ hn,h,div_self (zpow_ne_zero _ hn)])
  have := pairWeight_bounds a b p
  have := basisWeight_bounds c i
  omega

variable [CharZero k] {a b c : Weight} {p : BasisIndex a × BasisIndex b} {i : BasisIndex c}

/-- The channel inclusions preserve the full integral weight. -/
theorem inc_weight (h : inc q a b c p i ≠ 0) :
    pairWeight a b p = basisWeight c i := by
  have e := congrArg (fun M => M p i) (inc_intertwines hq a b c K)
  rw [action_K_diagonal hq, pairAction_K_diagonal hq,diagonal_mul,mul_diagonal,
    mul_comm (inc q a b c p i)] at e
  exact pairWeight_eq_of_zpow_eq hq (mul_right_cancel₀ h e)

/-- The channel projections preserve the full integral weight. -/
theorem proj_weight (h : proj q a b c i p ≠ 0) :
    pairWeight a b p = basisWeight c i := by
  have e := congrArg (fun M => M i p) (proj_intertwines hq a b c K)
  rw [action_K_diagonal hq, pairAction_K_diagonal hq,mul_diagonal,diagonal_mul,
    mul_comm (proj q a b c i p)] at e
  exact pairWeight_eq_of_zpow_eq hq (mul_right_cancel₀ h e)

end CatLib.VerlindeTwo
