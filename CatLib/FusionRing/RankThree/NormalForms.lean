/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.Tables
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # Rank-three based multiplication tables

The normal form in §2 of <https://hexagonmath.org/2611.00642v1> follows
from the table identities alone. The labels 0, 1 and 2 stand for 1, X and Y.
-/

@[expose] public section

namespace CatLib.RankThree

/-- Identification of any self-dual rank-three table with its presentation.
The equation for the four parameters then follows from `selfDualTable_laws`. -/
theorem self_dual_normal_form {t : FusionTable 3} (h : t.Laws 0 id) :
    t = selfDualTable (t 1 1 2) (t 2 2 1) (t 1 1 1) (t 2 2 2) := by
  have c₁ := h.coeff_cyclic 1 1 2
  have c₂ := h.coeff_cyclic 2 2 1
  obtain ⟨hu, hv, _, hp, hc, _⟩ := h
  have hcomm (i j k : Fin 3) : t i j k = t j i k := hc i j k
  simp only [id_eq] at c₁ c₂ hp
  have c₃ := hcomm 1 2 1
  have c₄ := hcomm 1 2 2
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [selfDualTable, hu, hv, hp] <;> omega

/-- If the duality exchanges X and Y, the unique based table is the
cyclic group table. This proof uses associativity and the integral gap
between consecutive squares. -/
theorem non_self_dual_normal_form {t : FusionTable 3} {d : Fin 3 → Fin 3}
    (h : t.Laws 0 d) (h₁ : d 1 = 2) (h₂ : d 2 = 1) :
    t = pointedTable := by
  have a := h.coeff_cyclic 1 1 2
  have b := h.coeff_cyclic 2 1 1
  have c := h.coeff_cyclic 2 2 1
  have e := h.coeff_cyclic 1 2 2
  obtain ⟨hu, hv, _, hp, hstar, ha⟩ := h
  have f := hstar 1 1 1
  have g := hstar 1 1 2
  simp only [h₁, h₂] at a b c e f g
  have hx := ha 1 1 2 1
  simp [Fin.sum_univ_three, hu, hv, hp, h₁] at hx
  have hsq : (t 1 1 2)^2 = (t 1 1 1)^2 + 1 := by
    rw [e, ← f, ← a, ← g] at hx
    nlinarith only [hx]
  have gt : t 1 1 1 < t 1 1 2 := by
    by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2]
  have hsucc := Nat.pow_le_pow_left (Nat.succ_le_of_lt gt) 2
  have hzero : t 1 1 1 = 0 := by nlinarith
  have hone : t 1 1 2 = 1 := by simpa [hzero, Nat.pow_eq_one] using hsq
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pointedTable, FusionTable.ofAdd, hu, hv, hp, h₁, h₂] <;> omega

end CatLib.RankThree
