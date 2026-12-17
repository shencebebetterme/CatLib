/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:29:47 +08:00
-/
import CatLib.NumberTheory.UnitMerge

/-! # Proper unit equations on smaller supports -/

open CatLib.UnitEquation

variable {K I : Type*} [Field K] {G : Subgroup Kˣ} [DecidableEq I]
    {s : Finset I} {a : I → K} {x : I → G}
    (h : Proper s a x) {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) {r : G} (hr : x j / x i = r)

include h hi hj hne hr in
example : Proper (s.erase j) (Function.update a i (a i + a j * r.val.val)) x :=
  h.merge hi hj hne hr

include h hi hj hne hr in
example : a i + a j * r.val.val ≠ 0 := by
  have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
  have hs := (h.merge hi hj hne hr).2 {i}
    (Finset.singleton_subset_iff.mpr hi') (Finset.singleton_nonempty i)
  intro hz
  apply hs
  simp [hz]

#print axioms CatLib.UnitEquation.sum_merge
#print axioms CatLib.UnitEquation.Proper.merge
