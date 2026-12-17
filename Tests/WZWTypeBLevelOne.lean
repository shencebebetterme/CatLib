/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:57:11 +08:00
-/
import CatLib.Modular.WZW.TypeBLevelOne

open CatLib.WZW CatLib.WZW.TypeB

example : (DynkinType.B 2).FirstWallVanishing 1 le_rfl := firstWall le_rfl

example : (DynkinType.B 3).FirstWallVanishing 1 le_rfl := firstWall (by decide)

example : (∑ j, y (n := 2) le_rfl 1 (exterior le_rfl (k := 2) le_rfl 2).val j) ≠
    ∑ j, y le_rfl 1 0 j :=
  sum_column_ne le_rfl 2 le_rfl le_rfl

#print axioms TypeB.firstWall
