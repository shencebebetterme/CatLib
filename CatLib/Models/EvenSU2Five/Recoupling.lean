/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenSU2Five.Pentagon

/-! # Pentagon and orthogonality for the even SU(2)₅ associator -/

@[expose] public section
noncomputable section
namespace CatLib.EvenSU2Five
open CatLib
/-- The verified real change-of-basis matrices define a complex recoupling.
Their inverse is their conjugate transpose. -/
def recoupling : channels.Recoupling ℂ where
  F := symbol
  supported a b c d u v hn := by
    by_contra h
    have no : allowedPaths a b c d u v = false := Bool.eq_false_iff.mpr h
    exact hn (by simp [symbol, entries_supported _ _ _ _ _ _ no, Entry.val])
  rows a b c d u v := by
    have h := Entry.SumEq.sound parameters (entries_rows a b c d u v)
    simp only [Entry.val_mul] at h
    rw [Fin.sum_univ_three]
    change _ = if u = v ∧ (allows a b u && allows u c d) = true then 1 else 0
    split_ifs with path
    · rw [ite_eq_left path] at h
      simpa [symbol] using congrArg Complex.ofReal h
    · rw [ite_eq_right path] at h
      simpa [symbol, show Entry.val parameters .zero = 0 from rfl] using congrArg Complex.ofReal h
  columns a b c d u v := by
    have h := Entry.SumEq.sound parameters (entries_columns a b c d u v)
    simp only [Entry.val_mul] at h
    rw [Fin.sum_univ_three]
    change _ = if u = v ∧ (allows b c u && allows a u d) = true then 1 else 0
    split_ifs with path
    · rw [ite_eq_left path] at h
      simpa [symbol] using congrArg Complex.ofReal h
    · rw [ite_eq_right path] at h
      simpa [symbol, show Entry.val parameters .zero = 0 from rfl] using congrArg Complex.ofReal h
  triangle a b d h := by simp [symbol, entries_triangle a b d h, channels]
  pentagon a b c d e x p z t := by
    have h := Entry.SumEq.sound parameters (entries_pentagon a b c d e x p z t)
    simp only [Entry.val_mul] at h
    simpa [Fin.sum_univ_three, symbol] using congrArg Complex.ofReal h

/-- The vacuum-to-vacuum coefficients in the self-dual channels are nonzero. -/
theorem symbol_vacuum_ne_zero (a : Fin 3) : symbol a a a a 0 0 ≠ 0 := by
  let x := parameters.x
  have invY : (x^2-x-1)*(x^2-1) = 1 := by linear_combination x * parameters.cubic
  have invX : (2+x-x^2)*x = 1 := by linear_combination -parameters.cubic
  have hy : x^2-x-1 ≠ 0 := fun h => by simp [h] at invY
  have hx : 2+x-x^2 ≠ 0 := fun h => by simp [h] at invX
  fin_cases a
  · norm_num [symbol, entry, allowedPaths, allows, channels, Entry.one, Entry.val, Cubic.val]
  · apply Complex.ofReal_ne_zero.mpr
    change Entry.val parameters (entry 1 1 1 1 0 0) ≠ 0
    rw [show entry 1 1 1 1 0 0 = .term ⟨-1,-1,1⟩ false false by decide]
    norm_num [Entry.val, Cubic.val]
    exact fun h => hy (by change parameters.x^2-parameters.x-1 = 0; linarith)
  · apply Complex.ofReal_ne_zero.mpr
    change Entry.val parameters (entry 2 2 2 2 0 0) ≠ 0
    rw [show entry 2 2 2 2 0 0 = .term ⟨2,1,-1⟩ false false by decide]
    norm_num [Entry.val, Cubic.val]
    exact fun h => hx (by change 2+parameters.x-parameters.x^2 = 0; linarith)

end CatLib.EvenSU2Five
