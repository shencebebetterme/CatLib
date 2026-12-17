/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:05:35 +08:00
-/
import CatLib.Modular.WZW.TypeE8Collision

open CatLib.WZW.TypeE8

example : Collision.value (v 7) 1 0 ≠ Collision.value (v 7) 1 1 := by
  simpa using (Collision.ne_first 0 (k := 7) le_rfl)

example : Collision.value (v 8) 1 2 ≠ Collision.value (v 8) 1 3 :=
  Collision.ne_second (by decide)

#print axioms Collision.first
#print axioms Collision.second
#print axioms vector_collision
