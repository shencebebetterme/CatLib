/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:42:21 +08:00
-/
import CatLib.Modular.WZW.HighestRoot

open CatLib.WZW

example : (DynkinType.G₂.rootPairing ℝ).root DynkinType.G₂.highestIndex =
    ![2, 3] := by
  rw [DynkinType.root_highestRoot]
  ext i
  fin_cases i <;> norm_num [DynkinType.mark, DynkinType.comark, DynkinType.corootScale,
    DynkinType.lacing, DynkinType.d]

example : ((DynkinType.B 3).rootPairing ℝ).coroot (DynkinType.B 3).highestIndex =
    ![1, 2, 1] := by
  rw [DynkinType.coroot_highestRoot]
  ext i
  fin_cases i <;> norm_num [DynkinType.comark]

#print axioms DynkinType.root_highestRoot
#print axioms DynkinType.coroot_highestRoot
#print axioms DynkinType.highestRoot_apply
