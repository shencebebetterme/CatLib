/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:39:07 +08:00
-/
import CatLib.Modular.WZW.TypeE7Arc

open CatLib.WZW CatLib.WZW.TypeE7

example : newIndices (⟨![1,0,0,0,0,0,1],by decide⟩ : Weight .E₇ 3) = {0,1,11} := by
  decide +kernel

example : newIndices (⟨![0,1,1,0,0,0,0],by decide⟩ : Weight .E₇ 5) = {0,5,6} := by
  decide +kernel

example : newIndices (⟨![1,1,0,0,0,0,0],by decide⟩ : Weight .E₇ 4) = {0,6,12} := by
  decide +kernel

#print axioms earlier_parent
#print axioms negative_interior
#print axioms position_other
#print axioms wrap_unique
