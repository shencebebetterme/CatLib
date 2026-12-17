/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:08:51 +08:00
-/
import CatLib.Modular.WZW.TypeE8Arc

open CatLib.WZW DynkinType TypeE8

example {k : ℕ} (a : Weight .E₈ k) (h : a.val 1 = a.val 2) :
    position a.val 6 = position a.val 7 := by
  have := position_67 a
  omega

example {k : ℕ} (a : Weight .E₈ k) (h₀ : a.val 0 = 1) (h₁ : a.val 1 = 2)
    (h₂ : a.val 2 = 0) : position a.val 6 = position a.val 9 := by
  have := position_69 a
  omega

#print axioms CatLib.WZW.TypeE8.position_strict
#print axioms CatLib.WZW.TypeE8.position_new_eq
