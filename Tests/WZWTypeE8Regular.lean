/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:15:46 +08:00
-/
import CatLib.Modular.WZW.TypeE8Regular
import CatLib.Modular.WZW.TypeE8Three

open CatLib.WZW DynkinType TypeE8

example {k : ℕ} (hk : 2 ≤ k) (a : Weight .E₈ k) (b : Before hk a)
    (h : 1 < a.val 7) : Solved hk a := by
  apply regular hk a b
  · rintro ⟨r,hr⟩
    simp [hr] at h
  · intro he
    simp [he] at h

#print axioms CatLib.WZW.TypeE8.arc_row
#print axioms CatLib.WZW.TypeE8.regular
#print axioms CatLib.WZW.TypeE8.three_zero
