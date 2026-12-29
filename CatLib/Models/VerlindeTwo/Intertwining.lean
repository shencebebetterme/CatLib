/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:34:49 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Channels
import Mathlib.Tactic.FinCases

/-! # The channel maps intertwine the generator actions -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Weight QuantumSL2Generator Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

include hq

theorem inc_intertwines (a b c : Weight) (g : QuantumSL2Generator) :
    pairAction q a b g * inc q a b c = inc q a b c * action q c g := by
  by_cases h : channel a b c
  · have hf := fourth hq
    cases a <;> cases b <;> cases c <;> simp [channel] at h <;> cases g <;>
      apply Matrix.ext <;> rintro ⟨i,j⟩ l <;>
      simp only [BasisIndex, highest] at i j l <;>
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, BasisIndex, highest, Fin.sum_univ_succ,
        inc, incEntry, pairAction, QuantumSL2.tensor, action, torus, Matrix.one_apply] <;> grind
  · simp [inc_zero q h]

theorem proj_intertwines (a b c : Weight) (g : QuantumSL2Generator) :
    proj q a b c * pairAction q a b g = action q c g * proj q a b c := by
  by_cases h : channel a b c
  · have hf := fourth hq
    cases a <;> cases b <;> cases c <;> simp [channel] at h <;> cases g <;>
      apply Matrix.ext <;> rintro l ⟨i,j⟩ <;>
      simp only [BasisIndex, highest] at i j l <;>
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, BasisIndex, highest, Fin.sum_univ_succ,
        proj, projEntry, pairAction, QuantumSL2.tensor, action, torus, Matrix.one_apply] <;> grind
  · simp [proj_zero q h]

end CatLib.VerlindeTwo
