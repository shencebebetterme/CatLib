/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:33:25 +08:00
-/
import CatLib.Modular.WZW.TypeE7TwistShift
import CatLib.Modular.WZW.TypeE7Collision
import CatLib.Modular.WZW.TypeE7Induction

/-! The first wrapped pair, as well as both equal-height pairs. -/

open CatLib.WZW.TypeE7

example : position ![0,0,0,0,0,0,8] 0 - position ![0,0,0,0,0,0,8] 11 = 2 * (8+18) := by
  decide +kernel

example : position ![0,1,1,0,0,0,0] 5 = position ![0,1,1,0,0,0,0] 6 := by decide +kernel

example : position ![1,2,0,0,0,0,0] 12 = position ![1,2,0,0,0,0,0] 6 := by decide +kernel

#print axioms vector_induction
#print axioms twist_shift
#print axioms vector_collision
