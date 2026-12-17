/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:06:18 +08:00
-/
import CatLib.Models.WZW.Fusion

open CatLib.WZW

example (a b c : Weight (.A 1) 4) :
    (DynkinType.A 1).verlinde 4 a b c = 0 ∨ (DynkinType.A 1).verlinde 4 a b c = 1 := by
  rw [A1.verlinde, CatLib.SlTwo.fusion_eq_ite]
  split <;> simp

example (x y : Weight .E₈ 1) : DynkinType.E₈.normalizedS 1 x y = 1 := by
  rw [← E8LevelOne.hopfLink_normalizedS, E8LevelOne.sMatrix_eq]

example (t : DynkinType) (x y : Weight t 0) : t.normalizedS 0 x y = 1 := by
  rw [← LevelZero.hopfLink_normalizedS, LevelZero.sMatrix_eq]

#print axioms A1.verlinde
#print axioms A1.verlinde_finrank
#print axioms A1.labels_charge
#print axioms LevelZero.verlinde_finrank
#print axioms E8LevelOne.verlinde_finrank
#print axioms DynkinType.normalizedS_singleton
