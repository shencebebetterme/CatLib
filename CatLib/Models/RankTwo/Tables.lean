/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.Table.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-! # Rank-two fusion rules -/

@[expose] public section

namespace CatLib.RankTwo

/-- Structure constants in the order 1, X. -/
def table (n : ℕ) : FusionTable 2 := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, n]]]

/-- For every natural multiplicity `n`, the quadratic rule defines an associative
based ring with unit zero and both basis elements self-dual. -/
theorem table_laws (n : ℕ) : (table n).Laws 0 id := by
  refine ⟨?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [table, Fin.sum_univ_two]

/-- With the unit numbered zero, the coefficient of the nonunit in its own square
completely determines a rank-two fusion table. -/
theorem table_normal_form {t : FusionTable 2} {d} (h : t.Laws 0 d) : t = table (t 1 1 1) := by
  obtain ⟨hu, hv, hi, hp, _, _⟩ := h
  have hd₀ : d 0 = 0 := by
    by_contra hn
    simpa [hu, hn] using hp 0 0
  have hd₁ : d 1 = 1 := by
    have : d 1 ≠ 0 := fun hh => (by decide : (1 : Fin 2) ≠ 0)
      ((show Function.Involutive d from hi).injective (hh.trans hd₀.symm))
    omega
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [table, hu, hv, hp, hd₁]

end CatLib.RankTwo
